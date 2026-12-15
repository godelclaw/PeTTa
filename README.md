## PeTTa

Efficient MeTTa language implementation in Prolog.

Please check out the [Wiki](https://github.com/patham9/PeTTa/wiki) for more information.

### Dependencies

- SWI-Prolog 11.1.0 or later, built from the
  [development sources](https://github.com/SWI-Prolog/swipl-devel): PeTTa relies on
  transaction, snapshot and retract fixes merged there on 2026-11-19.
  This version was tested with commit 79f1612.
- Python 3.x (for janus Python interop)

### Usage

Example run:

`time sh run.sh ./examples/nars_tuffy.metta`

### Staging

Code runs as it was translated, and every call is a fresh start:

- A file's function names and arities are registered before its forms run.
  A `!` query is translated when the loader reaches it.
- A function call runs the function as translated against the program at
  that call. The program is its equations `(= (f ...) ...)`, its
  declarations `(: f type)` and its translator rules. An edit of any of
  them translates again the stored code whose translation read what it
  changed, and a translator rule's expansions are computed again after
  every such edit. Other space rows, including rows with a variable in
  place of `=` or `:` or of the name, are data: a translator rule reads
  them when it runs, and editing them translates nothing again.
- Code that is already running keeps its translation. A plain application
  translated as data stays data in that unit after `add-atom` defines its
  head, and backtracking resumes a call with the clause alternatives it
  entered with.
- `eval` translates its operand when it runs. `call` invokes a predicate,
  and `reduce` dispatches on run-time values. For written-out `call` and
  `reduce` operands, nested arguments are translated in the surrounding unit.
- A match reads the space as it is at the call. Each pattern of a
  conjunctive match is read when it is reached: a lookup that is already
  running keeps the rows it started with, and a later one sees the space
  as it is then.

Use `(eval (f))` to translate an occurrence after `f` is defined. See the
[runnable example](examples/callquoteevalreduce.metta).

### Variables in a lambda

Each invocation of `|->` has its own parameters and its own variables
private to the body. The temporary `$y` below can therefore be 8 on the
first call and 9 on the second.

```metta
!(let $k 7
   (let $f (|-> ($x) (let $y (+ $k $x) $y))
     (Both ($f 1) ($f 2))))
```

A free name used elsewhere in the same form is shared, even when a
sibling lambda supplies the other use or the binding arrives later.
Repeated names within one invocation still unify. An inner lambda that
escapes keeps the bindings of the invocation that created it.

Quoted or stored syntax remains data. When `eval` receives an open lambda
as run-time data, its free variables can already belong to the caller.
It preserves these cells. Use `sealed` inside the lambda to copy selected
variables on each invocation.

### Returning a function

The equation head specifies how many inputs the function takes. Supplying
too few gives a partial application. An unsupported extra input produces an
arity error before the function body runs.

```metta
(= (add-to $k $x) (+ $k $x))
!(add-to 7 1)
!(let $f (add-to 7) (Both ($f 1) ($f 2)))
```

These queries give `8` and `(Both 8 9)`. To perform work or make a choice
when creating the function, return a callable value explicitly.

```metta
(= (choose-offset) (+ 1))
(= (choose-offset) (+ 10))
!(let $f (choose-offset) (Both ($f 1) ($f 2)))
```

There are two answers, `(Both 2 3)` and `(Both 11 12)`. Both calls in
each answer use the same choice. A choice inside the returned function
can still be made independently each time.

Older versions could add input positions to a definition when its body
returned a partial. For `(= (inc) (+ 1))`, write `((inc) 2)` to apply
the result. To keep the call `(inc 2)`, write `(= (inc $x) (+ 1 $x))`
and give any declaration the same inputs as the head.

When all applicable declarations give the same concrete arrow as the
result, PeTTa checks the returned function at invocation. For example,

```metta
(: make-adder (-> Number (-> Number Number)))
(= (make-adder $k) (|-> ($x) (+ $k $x)))
!(let $f (make-adder 7) ($f 2))
!(collapse ((make-adder 7) "wrong"))
```

The first query gives `9`. The second gives `()` because the argument
fails the Number check before the body runs. A literal lambda carries
the checks in its generated clause. A computed callable without its own
type can be returned as a checked partial. Its printed name can differ
from the underlying function's name. These guards are dynamic. They do
not infer polymorphic function types.

### List shape and term text

`get-metatype` reports `Expression` for a finite outer list ending in `()`.
`is-expr` checks the same shape. The expression `(quote (1 $x))` has a
complete outer list and an unknown element. The cell `(cons 1 $tail)` has an
open tail, so `is-expr` returns `False` and `get-metatype` has no result.
Use `is-ground` to check for unbound variables anywhere in a value. It
returns `False` for both examples and `True` for the improper cell
`(cons 1 2)`.

`decons-atom` exposes the head and tail of an existing cell. On an open
list, `size-atom` enumerates completions of increasing length.
`(once (size-atom (cons 1 $tail)))` returns `1` and binds the tail to `()`
in that solution.

`repr` formats values for display. The native cell `(cons 1 2)` and the
quoted expression `(quote (cons 1 2))` both display as `(cons 1 2)`.
`parse` reads that text as a three-element MeTTa expression.

To read back plain finite data, pair `repra` with SWI-Prolog's
[`atom_to_term/3`](https://www.swi-prolog.org/pldoc/doc_for?object=atom_to_term/3).
The writer and reader use Prolog term syntax and preserve the cell shape and
sharing of ordinary variables within the value.

```metta
!(import_prolog_function atom_to_term)
(= (read-repra $text)
   (let $_ (atom_to_term $text $value) $value))

!(test (read-repra (repra (cons 1 2))) (cons 1 2))
!(test (read-repra (repra (quote (cons 1 2)))) (quote (cons 1 2)))
```

Read the text with compatible Prolog syntax settings. Constraints and live
resources such as spaces require their own representation. See the
[runnable example](examples/list_shape_and_term_text.metta) for a round trip
with an open tail and shared variables.

### MORK and FAISS spaces

If MORK and FAISS is installed, execute `sh build.sh` to support MORK-based atom spaces and FAISS-based atom-vector spaces.

The following projects are cloned and built by build.sh:

**Repository:** [mork_ffi](https://github.com/patham9/mork_ffi) dependent on [trueagi-io/mork](https://github.com/trueagi-io/mork)

**Repository:** [faiss_ffi](https://github.com/patham9/faiss_ffi) dependent on [facebookresearch/faiss](https://github.com/facebookresearch/faiss)

### Extension libraries

Please check out [Extension libraries](https://github.com/trueagi-io/PeTTa/wiki/Extension-libraries) for a set of extension libraries that can be invoked from MeTTa files directly from the git repository.

Git imports retain the legacy URL-only, URL/build-command, and
URL/build-command/base-directory forms. For a reproducible detached checkout,
pass a fourth input in the order URL, build command, base directory, commit:

```metta
!(git-import! "https://example/repo.git" "" "./repos" "0123456789abcdef0123456789abcdef01234567")
```

Pinned imports accept only a full 40-character hexadecimal commit SHA;
abbreviated SHAs, branches, and tags are rejected.

## Notebooks, Servers, Browser

### Jupyter Notebook Support

A Jupyter kernel for PeTTa is available in a separate repository for interactive MeTTa development in notebooks.

**Repository:** [trueagi-io/jupyter-petta-kernel](https://github.com/trueagi-io/jupyter-petta-kernel)

Quick install:

```bash
# Set PETTA_PATH to this PeTTa installation
export PETTA_PATH=/path/to/PeTTa

# Clone and install the kernel
git clone https://github.com/trueagi-io/jupyter-petta-kernel.git
cd jupyter-petta-kernel
./install.sh
```

Please see the [jupyter-petta-kernel README](https://github.com/trueagi-io/jupyter-petta-kernel/blob/main/README.md) for detailed installation instructions and usage.

### MeTTa server

A HTTP server running MeTTa code is also available:

**Repository:** [MettaWamJam](https://github.com/trueagi-io/MettaWamJam)

Please see the [MettaWamJam README](https://github.com/trueagi-io/MettaWamJam/blob/main/README.md) for detailed installation instructions and usage.

### MeTTa in WASM

Since Swi-Prolog can be compiled to Web Assembly, one can embed PeTTa into websites.

Please see [Execution-in-browser](https://github.com/patham9/PeTTa/wiki/Execution-in-browser) for more information.
