# Mixing windows on Ramanujan graphs and bigraphs

Mack Grenfell · [Version 1.1.0](https://github.com/macklpgr/ramanujan-mixing-windows/releases/tag/v1.1.0) · [First edition](https://github.com/macklpgr/ramanujan-mixing-windows/releases/tag/v1.0.0)

[Read the paper](paper/main.pdf) · [TeX source](paper/main.tex) · [Interactive page](https://onlytheorems.com/paper/ramanujan-mixing-windows) · [Author’s page](https://mackgrenfell.com/maths/papers/ramanujan-mixing-windows)

How many steps does a walk need to forget where it started? On a fixed-degree Ramanujan graph, a walk that never immediately turns back crosses the mixing threshold in a bounded number of steps. Short cycles are allowed. The paper also treats biregular graphs and uses the correct side of a bipartite graph at each step.

For ordinary random walk, the tree radius in the Gaussian approximation changes by a logarithmic correction. This shifts the predicted mixing time by order log log n. The paper gives mixing times to bounded additive error in total variation and for 1 < p < 2, and a limiting profile in relative entropy.

## Reproduce the checks

The first program checks exact distances and collision probabilities on regular graphs, plus the filtered recurrence on a biregular example. The second checks the radial decomposition and tilted laws for the ordinary walk. Run from the repository root with Python 3.10 or later. Only the standard library is needed.

```sh
python3 -B check/checks.py
python3 -B check/radial.py
```

Compare with [the recorded output](check/output.txt). Finite examples cannot establish the general results.

## Lean proof of Theorem 1

[Window.regular_mixing](lean/Regular.lean) proves the upper and lower bounds for vertices and directed edges on a finite connected simple $(q+1)$-regular Ramanujan graph, $q\ge 2$. For $N=n$ or $N=n(q+1)$ respectively, take $m=\lceil\log_q N\rceil$ or one more. At $m+2h$ the worst-start total variation bounds are $(1+h)/q^h$ and $(1+(1+\sqrt q)h)/q^h$. The width in [vertex_window](lean/Mixing.lean) and [edge_window](lean/Regular.lean) is uniform over graphs and covers every time on either side of the window.

* [Walk](lean/Walk.lean) counts trajectories with multiplicity, proves uniformity and derives the normalized recurrence, including the first reversal correction.
* [Parity](lean/Parity.lean) identifies the reference law on both sides of a bipartite graph. [Spectrum](lean/Spectrum.lean) and [Vertex](lean/Vertex.lean) derive the expansion used in the [scalar estimate](lean/Window.lean) from the adjacency spectrum.
* [EdgeWalk](lean/EdgeWalk.lean) relates directed-edge paths to the transition operator. [EdgeBasis](lean/EdgeBasis.lean), [EdgeModes](lean/EdgeModes.lean) and [Edge](lean/Edge.lean) use the real symmetric argument on pages 2–3. It handles the extra reversal modes at both exceptional eigenvalues.

[Window.collision_window](lean/Collision.lean) proves the finite two-time criterion for the vertex $L^2$ window. Write $c_t$ for the chance that two independent walks from the same vertex end together. One still needs a uniform bound on $nc_m$ at both times. The paper makes no claim to the variance asymptotic in Nestoridi and Sarnak’s [Conjecture 1.8](https://arxiv.org/abs/2103.15176). Sections 2 and 3, including the unequal-degree and ordinary-walk results, have written proofs only.

### Build and replay

Use Lean 4.37.1. The [manifest](lean/lake-manifest.json) pins Mathlib and its dependencies. From the repository root, run

```sh
cd lean
export LEAN_NUM_THREADS=2
lake exe cache get $(awk '/^public import Mathlib/ {print $3}' *.lean | sort -u)
lake build
lake env lean Inspect.lean
lake env lean Audit.lean
./replay.sh
```

[Inspect](lean/Inspect.lean) prints the definitions and statements. Compare the audit with the [recorded output](lean/audit-output.txt). All 45 declarations use only `propext`, `Classical.choice` and `Quot.sound`. As a separate check, [replay.sh](lean/replay.sh) exports those declarations and their transitive dependencies with Lean’s `leanexport` and runs `leanchecker --from-export` in an empty kernel environment. The release passed both the build and replay.

The attached `source.zip` contains the standalone TeX source. In an empty directory, unpack it and run `SOURCE_DATE_EPOCH=1798545600 tectonic main.tex` with Tectonic 0.17.0.

## Authorship and review

OpenAI Codex, directed by Mack Grenfell, developed the mathematics, wrote the paper and ran the checks. Other Codex agents reviewed the arguments and searched the literature. No person has checked the proofs. This preprint has not been peer reviewed. Please open an issue if you find an error or an earlier result.

The [code](LICENSE) is available under the MIT licence and the [paper](paper/LICENSE) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
