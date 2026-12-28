# A lower bound above 3/2 for randomized online list update in the full-cost model

**Qian Peng, Peiwei Wu**

Sole corresponding author — [Qian Peng](mailto:qianpeng@student.unimelb.edu.au) · [ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)

[Preprint v1.0.1](https://doi.org/10.5281/zenodo.25696156) · [All versions](https://doi.org/10.5281/zenodo.25694205) · [MIT license](LICENSE)

In the full-cost model against an oblivious adversary, the infimum $\rho^*$
of randomized competitive ratios satisfies

$$
\rho^* \ge q = \frac{21122753271190593330782447}{14081713452060972057719641} > \frac{1500013}{1000000} = 1.500013.
$$

For **45,000,000,000 items**, every $0 \le r < q$ fails even with an
arbitrary finite additive constant for that size. Theorem 1 leaves open
whether $q$ is achievable and what the exact optimal ratio is.

## Comparison with earlier bounds

[Teia (1993)](https://doi.org/10.1016/0020-0190%2893%2990150-8) established
the full-cost benchmark of $3/2$ over unrestricted sizes.
[YWGS, Theorem 1 (3 December 2026)](https://github.com/YWGS/list-update-lower-bound/blob/5259182f656e8536eedabf7f345671c414820b86/full_cost_amplification.tex#L12)
gives $3/2 + 1650/149308321 \approx 1.500011051$ even when the algorithm
knows the total length and exact phase boundaries in advance. An algorithm
can ignore that information, so the bound also applies without announcements.
In this common setting $q$ is larger by about $0.00000195123$. The present
proof gives no such improvement when the announcements are available.

For researchers in competitive analysis of online algorithms and
self-organizing data structures, the issue is how much of a partial-cost
lower bound survives charging one more unit per request. The construction
controls that charge and the cost of restarting the game. Repeating the
game at a single list size prevents a size-dependent additive constant
from absorbing the gap.

## What the algorithm sees and pays

Both players start with the same permutation and serve each request
immediately. Either player may pay one per adjacent swap before access,
including after seeing the request. Access costs the item's **one-based
rank at access time**. Immediately afterwards, only the requested item
may move forward for free, by any distance including zero. Further paid
swaps are allowed. The offline player knows the whole word.

The adversary is **oblivious (non-adaptive)**. It fixes a finite word
independently of the algorithm's private seed. With that seed fixed, the
algorithm can use the entire observed prefix, including the current item,
with unrestricted memory and computation. It gets no lookahead, advance
notice of the horizon, phase announcement or stopping flag. It must give
the same response to a shared prefix whether the word ends there or
continues. Paid moves between observations can be deferred to the next
response. The free move must be decided at access.

For a real $r$ and natural size $n$, `CompetitiveAt n r` means

$$
\exists b\in\mathbb R\quad
\forall p\quad \exists R_p\quad \forall s\quad
\mathbb E[F_{R_p}(s)]\le r\,\mathrm{OPT}_p(s)+b .
$$

Here $p$ ranges over orders on `Fin n` and $s$ over finite words. The
constant $b$ may depend on $n$ and $r$ and is common to all initial orders.
The strategy may depend on $p$ and must work for every word. Expectation
is over the private seed alone. Each seed selects a legal strategy and
each fixed word's full cost must be integrable. An infinite mean on even
one word precludes a finite guarantee. Item and seed types live in Lean's
`Type`.

`Competitive r` adds $r \ge 0$ and requires `CompetitiveAt n r` at **every**
natural size, including $n=0$. At size zero only the empty word is possible.
At every size the empty word costs both players zero, so the inequality
forces $b \ge 0$ even though $b$ ranges over all reals.

## What Comparator compares

[UpdateChallenge.lean](UpdateChallenge.lean) defines the model independently
using only Mathlib imports. [UpdateSolution.lean](UpdateSolution.lean)
publicly imports the proved declarations through [Update.lean](Update.lean).
The modules are separate. Only the Challenge theorem bodies are placeholders.
The eight selected theorems appear in [configuration order](comparator.json).
No definition is separately selected. The five model statements from
`optimum` through `Online.normal` range over arbitrary finite item types.

| Declaration | Statement and proof location |
| --- | --- |
| [`Update.main_bound`](UpdateChallenge.lean#L172) | [Theorem 1](Update/Random.lean#L114) gives $\rho^* \ge q$, the strict inequality $q > 1.500013$ and failure of `CompetitiveAt` at the witness size for every $0 \le r < q$. |
| [`Update.fixed_size`](UpdateChallenge.lean#L180) | [Fixed-size form](Update/Random.lean#L103). If $r \ge 0$ and `CompetitiveAt 45000000000 r` holds, then $q \le r$. |
| [`Update.optimum`](UpdateChallenge.lean#L183) | [Offline attainment](Update/Model.lean#L121). For every starting order and word, `OPT` is the least full cost of a legal unit-weight schedule, with any final order allowed. |
| [`Update.transition`](UpdateChallenge.lean#L188) | [Lemma 2](Update/Base.lean#L300). For any request, endpoint orders and nonnegative real weights, the minimum partial cost is the inversion weight plus the sum of $w_x w_y$ over predecessors $y$ of the request $x$ common to both orders. Paid swaps and access attain it with no free movement. Zero weights are allowed. |
| [`Update.swap_price`](UpdateChallenge.lean#L193) | [Exchange identity](Update/Identities.lean#L12). If $a$ precedes $b$ initially and follows it finally, with every other pair unchanged, the distance equals $w_a w_b$ for arbitrary real weights. |
| [`Update.rank_one`](UpdateChallenge.lean#L198) | [Rank identity](Update/Rank.lean#L81). For every order and requested item, unit-weight partial access costs the number of predecessors, viewed as a real. |
| [`Update.Online.normal`](UpdateChallenge.lean#L201) | [Normalization](Update/Model.lean#L25). For every starting order, legal deterministic online strategy and word, cheapest transitions through the same prefix orders cost at most the actual full cost. |
| [`Update.two_competitive`](UpdateChallenge.lean#L205) | [Feasibility](Update/Random.lean#L62). Ratio two is competitive at every size. The proof uses move-to-front with additive constant zero, so the set defining $\rho^*$ is nonempty. |

A strict total order on a finite set specifies a permutation.
[`indexOf`](Update/Rank.lean#L32) gives the position bijection. Reversing
exactly one pair forces adjacency by transitivity. The pair sums count both
orientations and divide by two. Unit weights give one per adjacent swap
and zero-based rank for partial access. Adding the word length converts
partial cost to full cost on both sides. The actual online cost `Online.F`
uses cumulative legal spending. `full` uses minimum charges between orders.
[`cheapest`](Update/Model.lean#L36) realizes any prefix policy starting at
the given order by legal steps. Together with normalization this explains
why the auxiliary games can quantify over all prefix-to-order functions.

## How the lower bound survives full cost

Writing $P$ for partial cost and $F$ for full cost gives

$$
2F_{\rm on}-3F_{\rm off}=2P_{\rm on}-3P_{\rm off}-\lvert s\rvert.
$$

The proof must cover the last term. The following steps in the proof
library explain how. Proposition 3 and Lemmas 4–6 have no separate
entries in the comparison list.

1. **Proposition 3.** [The five-label game](Update/Game.lean#L382) has total
   mass $W=1{,}953{,}000$. With weights $(9,14,8,5,9)$ and the standard
   initial order, the online minimum including distance to a hidden target
   is 1,411,755,240 in mass units. The mass-weighted offline total is
   936,417,440. Lean labels 0–4 correspond to paper labels 1–5.
   [Integer potentials](Update/Table.lean#L819), the
   [order encoding](Update/Bridge.lean#L87) and
   [Bellman inequalities](Update/Bellman.lean#L137) give lower bounds.
   Lean checks the inequalities on the ten pair comparisons and verifies
   [an attaining policy and offline plans](Update/Game.lean#L202).
2. **Lemma 4.** [Expansion](Update/Expansion.lean#L85) replaces each label
   with a sweep through its items in entry order. At positive integer scale
   $m$, the offline list starts in consecutive groups of sizes $m w_x$.
   The online list can interleave them. [Sampling one representative per
   group](Update/Projection.lean#L81) gives a cross-group contribution
   scaling as $m^2$ while length grows linearly. On a group's last sweep,
   the offline player can [keep or reverse its order](Update/Offline.lean#L75)
   at the same cost. A hidden fair bit per touched group gives half a unit
   of expected disagreement per internal pair in that group.
3. **Lemmas 5 and 6.** [Pair estimates](Update/Pair.lean#L114) for single or
   triple requests give a [reset on shrinking prefixes](Update/Reset.lean#L204).
   The disagreement sign changes when a cut first separates the pair.
   [The group formula](Update/Identities.lean#L62) requires each chunk
   to lie in one group. [The loss bound](Update/Loss.lean#L55) accounts
   for pairs the selected cuts leave together.
4. **Theorem 1, §5.** [Each round](Update/Round.lean#L25) runs the reset
   before the expanded game. At $m=10^9$, [328 chunks and 327 reset
   blocks](Update/Numbers.lean#L369) give [totals](Update/Numbers.lean#L386)
   with $B>0$ and $A/B=q$. Expected online full cost plus the expected
   change in disagreement is at least $A/W$. The constructed offline
   schedule has expected full cost $B/W$. For a fixed number of rounds,
   the generator uses only the initial order and its own random choices.
   [Repetition](Update/Round.lean#L101) cancels intermediate disagreements,
   leaving at most $\binom{n}{2}$ at the end. Since the offline schedule
   bounds `OPT` from above, [averaging over private seeds](Update/Random.lean#L71)
   would force $\ell(A-rB)/W \le b+\binom{n}{2}$ for every number $\ell$
   of rounds if $r\ge 0$ were competitive there. For $r<q$ the left side
   grows without bound.

## Sources and limits

Peng and Wu adapt Teia-type blocks and the request prefixes, hidden targets
and decreasing prefixes of the [partial-cost preprint](https://github.com/cobybAI/list-update-lower-bound-1.5043/blob/a56ead8aeac60d38f4e0c2a32bc586ef15b3a5c8/main.tex).
The proof uses its own weighted game and selected cuts. It uses neither
the other preprint's numerical bound nor its Lean certificates.
[The source record](formalization.yaml) also identifies the classical
move-to-front argument and the literature comparisons.

Section 6 of Peng and Wu describes `verify.py`, an exact arithmetic check with
additional examples. It supplies no premise to Lean. A separate, unverified
external finite linear programming (LP) estimate near 1.50011 appears in
neither the v1.0.1 manuscript nor the formal proof. The historical
comparisons, the cited COMB upper bound of 1.6 and the extra experiments
are outside the formal claims. Novelty and priority are unknown.

## Project and credits

This repository retains `Update.lean` and all 23 modules under `Update/`
from the [v1.0.1 companion archive](https://zenodo.org/records/25696156/files/list-update-lb-lean4-v101.tar.gz)
unchanged. The [MIT license](LICENSE) covers this repository snapshot.
Zenodo lists CC BY 4.0 for the deposit.
The [Lake configuration](lakefile.toml) targets `Update` and `UpdateSolution`
by default with warnings treated as errors. `UpdateChallenge` has its own
target and warning settings. The [manifest](lake-manifest.json) pins
Mathlib and its dependencies for Lean 4.35.0.

Qian Peng and Peiwei Wu developed the framework and proof strategy and
reviewed and revised the manuscript and the scope of the formalization.
The manuscript's contribution statement credits AI assistants with proof
exploration, Lean formalization, verification scripts and drafting. AI
assistance also covered the repository packaging, the comparison with the
manuscript and the editorial review of these files.

## Verification history

The reported **2026-12-28 Google Colab High-RAM Linux** run passed
`lake --wfail build` and the separate `UpdateChallenge` build. The
6-kernel Comparator run using `lake comparator --inadvisably-no-sandbox --config comparator.json --paranoid`
passed with exit code 0 and zero `sorry` in the Solution. The only permitted
axioms were `propext`, `Quot.sound` and `Classical.choice`. The run preceded
the documentation edits. This records project testing only. No independent
human review, Palomar submission, approval or registration is claimed.
