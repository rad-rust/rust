use core::future::Future;
use core::pin::Pin;
use core::task::{Context, Poll};

#[stable(feature = "rad_protected", since = "1.95.0")]
pub type Regions<'a> = &'a [(*mut u8, usize, bool)];

#[rustc_diagnostic_item = "checkpoint_buffer_size"]
#[allow(dead_code)]
const BUFFER_SIZE: usize = 2048;

unsafe extern "Rust" {
    fn __rad_checkpoint(site: u32, regions: Regions<'_>) -> bool;
    fn __rad_await_effects(site: u32, regions: Regions<'_>);
    fn __rad_restore(site: u32, checkpoint: Regions<'_>, await_effects: Regions<'_>);
    fn __rad_sync();
}

#[stable(feature = "rad_protected", since = "1.95.0")]
pub struct Runtime;

impl Runtime {
    #[stable(feature = "rad_protected", since = "1.95.0")]
    #[rustc_diagnostic_item = "checkpoint"]
    pub fn checkpoint(site: u32, regions: Regions<'_>) -> bool {
        unsafe { __rad_checkpoint(site, regions) }
    }

    #[stable(feature = "rad_protected", since = "1.95.0")]
    #[rustc_diagnostic_item = "await_effects"]
    pub fn await_effects(site: u32, regions: Regions<'_>) {
        unsafe { __rad_await_effects(site, regions) }
    }

    #[stable(feature = "rad_protected", since = "1.95.0")]
    #[rustc_diagnostic_item = "restore"]
    pub fn restore(site: u32, checkpoint: Regions<'_>, await_effects: Regions<'_>) {
        unsafe { __rad_restore(site, checkpoint, await_effects) }
    }

    #[stable(feature = "rad_protected", since = "1.95.0")]
    pub fn sync() {
        unsafe { __rad_sync() }
    }
}

#[stable(feature = "rad_protected", since = "1.95.0")]
pub fn checkpoint() -> impl Future<Output = ()> {
    Yield::new()
}

#[stable(feature = "rad_protected", since = "1.95.0")]
struct Yield {
    ready: u32,
}

impl Yield {
    fn new() -> Self {
        Self { ready: 25 }
    }
}

impl Future for Yield {
    type Output = ();

    fn poll(mut self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<()> {
        if self.ready == 0 {
            return Poll::Ready(());
        }
        self.ready -= 1;
        cx.waker().wake_by_ref();
        Poll::Pending
    }
}
