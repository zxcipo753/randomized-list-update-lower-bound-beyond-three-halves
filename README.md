# A lower bound above 3/2 for randomized online list update in the full-cost model

**Qian Peng** (corresponding author, [email](mailto:qianpeng@student.unimelb.edu.au), [ORCID](https://orcid.org/0009-0009-2486-2485)) and **Peiwei Wu** ([ORCID](https://orcid.org/0009-0008-3096-1669))  
December 28, 2026

[Version DOI](https://doi.org/10.5281/zenodo.25694206) · [Read the preprint](main.pdf) · [LaTeX source](main.tex) · [Exact verifier](verify.py)

For randomized online list update against an oblivious adversary, we prove

$$
\rho^* \ge \frac{21122753271190593330782447}{14081713452060972057719641} > 1.500013.
$$

Each access costs its one-based rank. The requested item may move forward for free immediately after access, and adjacent swaps cost one at any time. The algorithm sees no future requests or stopping time. The construction uses a fixed list of 45 billion items and allows an additive constant depending on the list size.

The gain over [Teia's lower bound of 1.5](https://doi.org/10.1016/0020-0190%2893%2990150-8) is small. [COMB, due to Albers, von Stengel and Werchner](https://doi.org/10.1016/0020-0190%2895%2900142-Y), gives the upper bound of 1.6. The optimal competitive ratio remains open.

## Reproduce the finite calculation

Run the following command from the directory containing the verifier, using Python 3 with assertions enabled. Only the standard library is required.

```sh
OMP_NUM_THREADS=1 python3 -B verify.py
```

A successful run exits with status 0 and ends with

```text
Exact ratio lower bound 21122753271190593330782447/14081713452060972057719641 > 1.500013
```

| Part of the paper | What the verifier checks |
| --- | --- |
| Five-label game, Section 2 | All 72,000 transitions with and without free moves, the twelve offline costs, and the online values from all 120 starting orders using two recursions |
| Sweep and reset, Sections 3 and 4 | Two-item inequalities, two small expanded games, and all eight four-item cut choices |
| Full cost, Section 5 | Integer roots for the 328 chunk endpoints, exact totals, and the excess over 3/2 after charging length |

The small examples test the general argument. The proof of the projection, hidden orientations, signed potential and oblivious repetition is in the manuscript. The verifier does not build a list of 45 billion items.

## Check the package and build the paper

Check the distributed files against the manifest before recompiling. A local PDF build may have different metadata.

```sh
shasum -a 256 -c SHA256SUMS.txt
```

The source includes its bibliography. Run Tectonic in the directory containing the source.

```sh
/opt/homebrew/bin/tectonic main.tex
```

[Citation metadata](CITATION.cff) identifies the accompanying software. The [deposit metadata](.zenodo.json) describes the preprint.

## Lean 4 formalization

The companion archive `list-update-lb-lean4-v101.tar.gz` provides an end-to-end Lean 4 formalization of all six numbered results without custom axioms.
