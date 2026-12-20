//! Values computed by queries that use MIR.

use std::fmt::{self, Debug};

use rustc_abi::{FieldIdx, PackCoroutineLayout, VariantIdx};
use rustc_data_structures::fx::FxIndexMap;
use rustc_errors::ErrorGuaranteed;
use rustc_index::IndexVec;
use rustc_index::bit_set::{BitMatrix, DenseBitSet};
use rustc_macros::{StableHash, TyDecodable, TyEncodable, TypeFoldable, TypeVisitable};
use rustc_span::def_id::{DefId, LocalDefId};
use rustc_span::{Span, Symbol};

use super::{ConstValue, Local, Mutability, Place, SourceInfo, StatementId};
use crate::ty::{self, CoroutineArgsExt, Ty};

rustc_index::newtype_index! {
    #[stable_hash]
    #[encodable]
    #[debug_format = "_s{}"]
    pub struct CoroutineSavedLocal {}
}

#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(TyEncodable, TyDecodable, StableHash, TypeFoldable, TypeVisitable)]
pub struct CoroutineSavedTy<'tcx> {
    pub ty: Ty<'tcx>,
    /// Source info corresponding to the local in the original MIR body.
    pub source_info: SourceInfo,
    /// Whether the local should be ignored for trait bound computations.
    pub ignore_for_traits: bool,
    /// The name for debuginfo.
    pub debuginfo_name: Option<Symbol>,
}

/// The layout of coroutine state.
#[derive(Clone, PartialEq, Eq)]
#[derive(TyEncodable, TyDecodable, StableHash, TypeFoldable, TypeVisitable)]
pub struct CoroutineLayout<'tcx> {
    /// The type of every local stored inside the coroutine.
    pub field_tys: IndexVec<CoroutineSavedLocal, CoroutineSavedTy<'tcx>>,

    /// Which of the above fields are in each variant. Note that one field may
    /// be stored in multiple variants.
    pub variant_fields: IndexVec<VariantIdx, IndexVec<FieldIdx, CoroutineSavedLocal>>,

    /// The source that led to each variant being created (usually, a yield or
    /// await).
    pub variant_source_info: IndexVec<VariantIdx, SourceInfo>,

    /// Which saved locals are storage-live at the same time. Locals that do not
    /// have conflicts with each other are allowed to overlap in the computed
    /// layout.
    #[type_foldable(identity)]
    #[type_visitable(ignore)]
    pub storage_conflicts: BitMatrix<CoroutineSavedLocal, CoroutineSavedLocal>,

    /// Coroutine layout packing
    #[type_foldable(identity)]
    #[type_visitable(ignore)]
    pub pack: PackCoroutineLayout,
}

impl Debug for CoroutineLayout<'_> {
    fn fmt(&self, fmt: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt.debug_struct("CoroutineLayout")
            .field_with("field_tys", |fmt| {
                fmt.debug_map().entries(self.field_tys.iter_enumerated()).finish()
            })
            .field_with("variant_fields", |fmt| {
                let mut map = fmt.debug_map();
                for (idx, fields) in self.variant_fields.iter_enumerated() {
                    map.key_with(|fmt| {
                        let variant_name = ty::CoroutineArgs::variant_name(idx);
                        if fmt.alternate() {
                            write!(fmt, "{variant_name:9}({idx:?})")
                        } else {
                            write!(fmt, "{variant_name}")
                        }
                    });
                    // Force variant fields to print in regular mode instead of alternate mode.
                    map.value_with(|fmt| write!(fmt, "{fields:?}"));
                }
                map.finish()
            })
            .field("storage_conflicts", &self.storage_conflicts)
            .finish()
    }
}

/// The result of the `mir_const_qualif` query.
///
/// Each field (except `tainted_by_errors`) corresponds to an implementer of the `Qualif` trait in
/// `rustc_const_eval/src/transform/check_consts/qualifs.rs`. See that file for more information on each
/// `Qualif`.
#[derive(Clone, Copy, Debug, Default, TyEncodable, TyDecodable, StableHash)]
pub struct ConstQualifs {
    pub has_mut_interior: bool,
    pub needs_drop: bool,
    pub needs_non_const_drop: bool,
    pub tainted_by_errors: Option<ErrorGuaranteed>,
}
/// Outlives-constraints can be categorized to determine whether and why they
/// are interesting (for error reporting). Order of variants indicates sort
/// order of the category, thereby influencing diagnostic output.
///
/// See also `rustc_const_eval::borrow_check::constraints`.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
#[derive(TyEncodable, TyDecodable, StableHash, TypeVisitable, TypeFoldable)]
pub enum ConstraintCategory<'tcx> {
    Return(ReturnConstraint),
    Yield,
    UseAsConst,
    UseAsStatic,
    TypeAnnotation(AnnotationSource),
    Cast {
        is_raw_ptr_dyn_type_cast: bool,
        /// Whether this cast is a coercion that was automatically inserted by the compiler.
        is_implicit_coercion: bool,
        /// Whether this is an unsizing coercion and if yes, this contains the target type.
        /// Region variables are erased to ReErased.
        unsize_to: Option<Ty<'tcx>>,
    },

    /// Contains the function type if available.
    CallArgument(Option<Ty<'tcx>>),
    CopyBound,
    SizedBound,
    Assignment,
    /// A constraint that came from a usage of a variable (e.g. in an ADT expression
    /// like `Foo { field: my_val }`)
    Usage,
    OpaqueType,
    ClosureUpvar(FieldIdx),

    /// A constraint from a user-written predicate
    /// with the provided span, written on the item
    /// with the given `DefId`
    Predicate(Span, DefId),

    /// A "boring" constraint (caused by the given location) is one that
    /// the user probably doesn't want to see described in diagnostics,
    /// because it is kind of an artifact of the type system setup.
    Boring,
    // Boring and applicable everywhere.
    BoringNoLocation,

    /// A constraint that doesn't correspond to anything the user sees.
    Internal,

    /// An internal constraint added when a region outlives a placeholder
    /// it cannot name and therefore has to outlive `'static`. The argument
    /// is the unnameable placeholder and the constraint is always between
    /// an SCC representative and `'static`.
    OutlivesUnnameablePlaceholder(
        #[type_foldable(identity)]
        #[type_visitable(ignore)]
        ty::RegionVid,
    ),

    // FIXME(-Zassumptions-on-binders): this is a temporary hack until we support
    // proper diagnostics for solver region constraints.
    SolverRegionConstraint(Span),
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
#[derive(TyEncodable, TyDecodable, StableHash, TypeVisitable, TypeFoldable)]
pub enum ReturnConstraint {
    Normal,
    ClosureUpvar(FieldIdx),
}

#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
#[derive(TyEncodable, TyDecodable, StableHash, TypeVisitable, TypeFoldable)]
pub enum AnnotationSource {
    Ascription,
    Declaration,
    OpaqueCast,
    GenericArg,
}

/// The constituent parts of a mir constant of kind ADT or array.
#[derive(Copy, Clone, Debug, StableHash)]
pub struct DestructuredConstant<'tcx> {
    pub variant: Option<VariantIdx>,
    pub fields: &'tcx [(ConstValue, Ty<'tcx>)],
}

/// Saves the borrow checker results to generate the set of writes we need to checkpoint
#[derive(Debug, Default, StableHash)]
pub struct BorrowCheckResult<'tcx> {
    /// The fully resolved hidden types of the opaque types the bodies define
    pub hidden_types: FxIndexMap<LocalDefId, ty::DefinitionSiteHiddenType<'tcx>>,
    /// Also saves the Polonius type-checker liveness stuff, per body
    pub loans: FxIndexMap<LocalDefId, BodyLoans<'tcx>>,
}

rustc_index::newtype_index! {
    /// A loan in [`BodyLoans::loans`]
    #[stable_hash]
    #[encodable]
    #[orderable]
    #[debug_format = "l{}"]
    pub struct LoanId {}
}

/// The write set of the two checkpoints at each `.await` of a coroutine.
#[derive(Clone, Debug, TyEncodable, TyDecodable, StableHash)]
pub struct CheckpointTable {
    /// Initial checkpoint at the function entry, i.e. the arguments
    pub entry: Vec<(CheckpointObject, Depth)>,
    /// Map the data to be checkpointed to the interval endpoints
    pub intervals: FxIndexMap<(IntervalStart, IntervalEnd), AwaitCheckpoints>,
}

/// The two checkpoints needed for each interval.
#[derive(Clone, Debug, TyEncodable, TyDecodable, StableHash)]
pub struct AwaitCheckpoints {
    /// Values written to from the start of the interval to the start of the current `.await`
    pub interval_writes: Vec<(CheckpointObject, Depth)>,
    /// Live values written at interval start which a rollback needs to restore
    pub restore_writes: Vec<(CheckpointObject, Depth)>,
    /// The side effects of the `.await` call
    pub effects: Vec<(CheckpointObject, Depth)>,
    /// The statement Id of the terminator of the basic block the leads into the polling loop
    pub loop_head: StatementId,
    /// Ids of the statements before which `effects` is taken (the awaitee's `StorageDead`s)
    pub ends: Vec<StatementId>,
}

/// Where an interval of code between checkpoints starts
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, TyEncodable, TyDecodable, StableHash)]
pub enum IntervalStart {
    /// The function entry
    Entry,
    /// The end of the `.await` with this index, at its awaitee's `StorageDead`
    Await(usize),
}

/// Where an interval of code between checkpoints ends
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, TyEncodable, TyDecodable, StableHash)]
pub enum IntervalEnd {
    /// The loop head of the `.await` with this index
    Await(usize),
    /// The function return
    Return,
}

impl IntervalStart {
    /// The coroutine state that the restore site of this start writes
    pub fn state(self) -> VariantIdx {
        match self {
            IntervalStart::Entry => VariantIdx::from_usize(ty::CoroutineArgs::UNRESUMED),
            IntervalStart::Await(index) => {
                VariantIdx::from_usize(ty::CoroutineArgs::RESERVED_VARIANTS + index)
            }
        }
    }
}

TrivialTypeTraversalImpls! { CheckpointTable }

/// Something a checkpoint copies
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, TyEncodable, TyDecodable, StableHash)]
pub enum CheckpointObject {
    /// The coroutine's state, which `StateTransform` writes at every suspension
    Discriminant,
    /// A local `StateTransform` stores in the future, as slot `_sN` of the coroutine layout
    Saved(FieldIdx, CoroutineSavedLocal),
    /// A captured upvar (an argument of the async fn), or all of them if the field is unknown
    Upvar(Option<FieldIdx>),
    /// A local in the `poll` frame that is live after an `.await` but not stored in the future
    Stack(Local),
    /// Memory outside the future, reached through a reference
    Outside,
}

/// How much of an object a checkpoint copies
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, TyEncodable, TyDecodable, StableHash)]
pub enum Depth {
    /// Only the object's own bytes
    Shallow,
    /// The object and everything reachable through the references inside it
    Deep,
}

/// The memory outside the body that a pointer can hold, from the least to the most that a
/// checkpoint must do about it
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, TyEncodable, TyDecodable, StableHash)]
pub enum OutsideKind {
    /// The lifetime is only in `PhantomData`, as in a peripheral token, so it points to nothing
    Token,
    /// Shared memory without interior mutability, which nothing can write
    ReadOnly,
    /// Shared memory with interior mutability. Tasks can't name such statics, so it comes from
    /// strangelove
    Kernel,
    /// Exclusive memory, which only the task can write
    Exclusive,
    /// Memory behind a raw pointer, `dyn`, or a type the analysis can't see into
    Unknown,
}

impl OutsideKind {
    /// Whether a checkpoint must copy memory of this kind
    pub fn copied(self) -> bool {
        self >= OutsideKind::Exclusive
    }
}

/// A list of loans for each body and the liveness during each statement
#[derive(Debug, StableHash)]
pub struct BodyLoans<'tcx> {
    /// Alias analysis results from Polonius mapped to each LoanId
    pub loans: IndexVec<LoanId, Option<(Place<'tcx>, Mutability)>>,
    /// Instructions that need an alias analysis and the liveness info
    pub instructions: FxIndexMap<StatementId, InstructionLoans>,
    /// What callers can assume a `#[rad::checkpoint]` fn writes
    pub summary: Option<RadWriteSummary>,
    /// The upvars written to by an async body, in field order
    pub written_upvars: Option<Vec<FieldIdx>>,
}

/// The memory that a call to a `#[rad::checkpoint]` fn can write.
#[derive(Clone, Debug, TyEncodable, TyDecodable, StableHash)]
pub struct RadWriteSummary {
    /// The lifetimes of the argument types that the callee can write through.
    pub written: DenseBitSet<usize>,
    /// The memory that the callee can also write, that none of its arguments lead to.
    pub other: Option<OutsideKind>,
}

/// Instructions that are writes through a pointer, calls, drops or suspensions
#[derive(Debug, StableHash)]
pub struct InstructionLoans {
    /// Live loans at the instruction's point
    pub live: DenseBitSet<LoanId>,
    /// Set of eligible loans that are still alive at the instruction
    pub reachable: Option<DenseBitSet<LoanId>>,
    /// The memory not borrowed in this body that those pointers can also hold
    pub outside: Option<OutsideKind>,
    /// Whether the instruction is a call that used the callee's [`RadWriteSummary`]
    pub summary: bool,
    /// The places in the future that can hold the copied outside memory, or `None` if a place
    /// outside the future can also hold it
    pub holders: Option<OutsideHolders>,
}

/// The places in the future whose types can hold a reference to some outside memory, kept here
/// since lifetimes are erased by the time `RadWriteSets` runs.
#[derive(Debug, Default, StableHash)]
pub struct OutsideHolders {
    pub locals: Vec<Local>,
    pub upvars: Vec<FieldIdx>,
}
