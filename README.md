# Code for *Don't Call It Obvious*

Famous Theorems

All the code from *Don't Call It Obvious* by Cole Ducade (Time & Compound Lab).

## Get the code

- Click the green **Code** button, then **Download ZIP**.
- Or with git: `git clone https://github.com/time-compound-lab/dont-call-it-obvious-lean-en.git`

## Run it

Requirements: Lean 4 (install with elan; the version, 4.34.1, is set by lean-toolchain) and Mathlib v4.34.1 (fetched by lake exe cache get below). Appendix B shows how to install them.

Example:

```
lake exe cache get
lake build
```

## Layout

Each chapter is one file: `JimeiEn/Ch01.lean` is Chapter 1, `JimeiEn/Ch16.lean` is Chapter 16. `Problems.lean` holds the exercises as printed (with sorry), and `Exercises.lean` the answers from Appendix C. The code appears in the same order as in the book. If `lake build` succeeds, Lean has accepted the code of every chapter (the only warnings are declaration uses 'sorry', from the exercises). To check one chapter, type `lake build JimeiEn.Ch05`. Code the book shows on purpose to produce an error is left out.

## License

MIT. Copy it, change it, use it.
