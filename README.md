# Mixing windows on Ramanujan graphs and bigraphs

Mack Grenfell · 29 December 2026

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Interactive page](https://onlytheorems.com/paper/ramanujan-mixing-windows) · [Author’s page](https://mackgrenfell.com/maths/papers/ramanujan-mixing-windows)

How many steps does a walk need to forget where it started? On a fixed-degree Ramanujan graph, a walk that never immediately turns back crosses the mixing threshold in a bounded number of steps. Short cycles are allowed. The paper also treats biregular graphs and uses the correct side of a bipartite graph at each step.

For ordinary random walk, the tree radius in the Gaussian approximation changes by a logarithmic correction. This shifts the predicted mixing time by order log log n. The paper gives mixing times to bounded additive error in total variation and for 1 < p < 2, and a limiting profile in relative entropy.

## Reproduce the checks

The first program checks path counts and exact distances on small regular and biregular graphs. The second checks the radial decomposition and tilted laws for the ordinary walk. Run from the repository root with Python 3.10 or later. Only the standard library is needed.

```sh
python3 -B check/checks.py
python3 -B check/radial.py
```

Compare with [the recorded output](check/output.txt). Finite examples cannot establish the general results.

## Lean proof of the scalar bound

[Window.lean](lean/Window.lean) proves the numerical estimate for the regular vertex walk from a spectral expansion, a recurrence and bounds on the coefficients and probabilities. The graph interpretation, construction of the expansion and remaining results are proved in prose.

With Lean 4.37.1 and Lake installed, run the following from the repository root.

```sh
cd lean
lake update
lake exe cache get
lake env lean Window.lean
```

The [axiom report](lean/audit-output.txt) is from the pinned Mathlib revision.

## Authorship and review

OpenAI Codex, directed by Mack Grenfell, developed the mathematics, wrote the paper and ran the checks. Other Codex agents reviewed the arguments and searched the literature. No person has checked the proofs. This preprint has not been peer reviewed. Please open an issue if you find an error or an earlier result.

The [code](LICENSE) is available under the MIT licence and the [paper](paper/LICENSE) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
