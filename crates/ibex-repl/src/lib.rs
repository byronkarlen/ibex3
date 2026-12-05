//! Optional interactive JavaScript/TypeScript REPL for `ibex3`.
//!
//! Built as a separate binary crate (`ibex3-repl`) so the shipped `ibex3` AOT runtime binary
//! stays free of parser/compiler and terminal-editor overhead.

pub mod complete;
pub mod format;
pub mod line_editor;
pub mod module_loader;
pub mod runtime;
pub mod transform;

pub use complete::{CompletionResult, complete};
pub use format::{format_repl_error, format_repl_value};
pub use line_editor::{History, LineEditor, ReadLineResult};
pub use runtime::{EvalOutcome, Repl, ReplConfig};
pub use transform::{SyntaxMode, TransformedInput, is_incomplete, transform_repl_input};
