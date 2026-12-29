# Is the proposed spin threshold too high?

This note develops the four-pair and three-function tests. The subsequent [one-row theorem](../observations/PC141Shear.lean) uses boosts to keep just one of the three functions. For a prescribed cut the [single joint test](../observations/PC141SingleTest.lean) is another option when unbounded real-time smearings are available. See Sections 8–9 of the [paper](../paper.pdf).

The threshold test uses just two components of the rank-two species in the frame fixed by PC-141. Set

$$
 u=T_{12},\qquad v=T_{02}.
$$

Read one event on each side of a rational reflection pair, using the windows for $u$ and $v$. Retain the four ordered pairings $uu,uv,vu,vv$, including the tensor phases. The observation associated to $p$ is $E_D(p)$, written `StressPair.values D p`. A [point](PC141TwoPoint.lean) contains the two component choices and two rational configurations. No identity operator, scalar field insertion or higher-order observation occurs in this table.

## What transfers between theories?

For Wightman hierarchies $B,D$ on the same labels, equality of these readings implies

$$
 \operatorname{Threshold}(B,\delta)
 \quad\Longleftrightarrow\quad
 \operatorname{Threshold}(D,\delta).
$$

Apply `StressPair.transfer` in each direction. In this assertion the two selected fields need only be components of a rank-two species. Stress conservation and a time-translation commutator are used later to infer the physical mass bound. The table by itself cannot establish those conditions for every completion.

## Finite comparison with errors

For one insertion $w_{i,f}=[(i,f)]$, define

$$
 q_D(i,f)=\operatorname{Re} W_D(w_{i,f}^*w_{i,f}).
$$

Fix real upper bounds $C_i(f)$ on these diagonal forms for $i\in\{u,v\}$. They may depend on the entire smearing. They must work for every comparison theory used in any experiment.

Suppose the target $D$ has the Wightman axioms and **fails** the proposed spin threshold $\delta$. [StressPair.robust_separation](PC141TwoPoint.lean) gives a finite selection $J$ and $\varepsilon>0$ such that

$$
 \left(\forall p\in J,\ |g(p)-E_D(p)|\le\varepsilon\right)
 \quad\Longrightarrow\quad
 \forall B\quad \exists p\in J,\quad |E_B(p)-g(p)|>\varepsilon ,
$$

where $B$ ranges over Wightman hierarchies with the proposed spin threshold and $q_B(i,f)\le C_i(f)$ at both components for all $f$. For an empty selection the premise means that all requested error inequalities hold. The theorem permits the comparison class itself to be empty. Neither equations of motion nor any physical lower mass bound enter the comparison.

The logical order matters. For each proposed $C$ the proof chooses one selection and tolerance that work for the entire class. With no fixed cap there is no uniform finite test in the theorem. The proof gives no computational bound on $|J|$ or on $\varepsilon$.

### Proof

1. `products` bounds every product smearing of the four mixed two-point functions by Cauchy–Schwarz using just the two one-field forms.
2. `pair_limit` applies [single-tuple convergence](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/TensorWightman/FiniteConvergence.lean) to one ordered combination at a time. It uses the reflected pair of windows, removes the known nonzero phase and obtains weak convergence for every two-point Schwartz test of these labels.
3. `spin_limit` applies this to the four fixed cutoff packets of [spinRead](../PC141Limits.lean). If the witness threshold holds eventually, `threshold_limit` passes it to the target.
4. Suppose a witness existed for every finite request and positive accuracy. Order the requests by increasing inclusion and decreasing tolerance. The resulting net converges in the four observed pairings. The threshold would pass to the target. Negating this gives a finite obstruction. The triangle inequality with one third of the separating tolerance allows error in the data.

Conversely, if the target has the threshold, choose its own diagonal forms as bounds. It supplies every witness. `threshold_iff` combines these implications. If the target also has the [normalized stress laws](../PC141LowOrders.lean) and $\delta>0$, `gap_of_experiments` yields the physical lower bound $\delta/2$.

## Finite scalar assignments

`StressPair.exactData` turns the table into scalar equations. [StressPair.trials_iff](PC141TwoPoint.lean) states that for an admissible target with the normalized stress laws, the [scalar trial criterion](../limits/PC141Scalar.lean) with those equations is equivalent to positivity of $\delta$ and the actual threshold of the target. Only this two-component table is prescribed as observations. The trial variables still range over arbitrary packets needed to impose the Wightman and stress laws. See [the standalone existence test](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/EXISTENCE.md) for the independent envelope and cluster schedule.

For countably many species, `rational_iff` selects a countable subfamily $Q$ of the additional equations. For $\delta>0$, `RationalChecks Q` is equivalent to the target's threshold. A successful completion forces the physical bound in every system with the same readings **and** normalized stress laws by `gap_of_trials`.

## A sharp positive and negative example

Let $D_m$ be the explicit [free scalar and stress family](../free/PC141FreeLabels.lean) of mass $m>0$. In [PC141SharpTrials](PC141SharpTrials.lean) the positive threshold $\delta$ can be arbitrarily close to the edge on either side.

| Claim | Lean theorem in `PC141.Tensor.Free` |
| --- | --- |
| Finite scalar feasibility for these readings holds exactly for $0<\delta\le 2m$. | `stress_trials` |
| At positive $\delta$, there is a countable reduction whose rational trials are solvable exactly for $\delta\le2m$. | `stress_rational` |
| At positive $\delta$, one envelope permits arbitrarily precise comparison on every finite selection exactly for $\delta\le2m$. | `stress_approximation` |
| At $\delta>2m$, for every two-field diagonal cap there is a separating finite selection and a positive error margin. | `stress_separation` |
| At $\delta>2m$, every full packet envelope and cluster schedule fail on some finite scalar problem at positive tolerance. | `stress_infeasible` |
| Every admissible completion agreeing on the five balanced groups through order four has a nontrivial vacuum sector, physical edge $m$, reduced spectrum $[m,\infty)$ and probe mass set $[2m,\infty)$. | `balanced_saturation` |

The last claim uses the larger data set to include the scalar two-point function. It does not equate the full joint spectral measures of all completions.

## Three rows with a fixed first event

Write $u=T_{12}$ and $v=T_{02}$ in the frame of the application. Choose any rational left nodes $a_u,a_v$ in the two one-field windows. Let $E_D$ be the reflection entry including the Wick phases. The retained functions are

$$
  p\mapsto E_D((u,a_u),(u,p)),\qquad
  p\mapsto E_D((u,a_u),(v,p)),\qquad
  p\mapsto E_D((v,a_v),(v,p)).
$$

Each right event $p$ runs over the rational points of the corresponding right window. These are three functions, each evaluated on a dense set. Three numbers would be insufficient for this argument.

The proof of `StressRows.full_limit` first recovers the corresponding three ordered two-point distributions using `pinned_limit`. This allows both events to vary. Hermiticity of the reflection Gram matrix then recovers the fourth combination by conjugating the transposed entry. Transposing a row with the left event fixed would give only a column.

For Wightman systems on the same labels, exact agreement transfers the spin threshold in both directions by `StressRows.transfer`. For approximation, fix common bounds $C_i(f)$ on the one-field diagonal forms of the two selected components for all smearings. If the target fails the proposed threshold, `StressRows.robust_separation` supplies finitely many retained readings and a positive error margin. Every perturbation within that margin still separates the target from all Wightman competitors with those bounds and threshold. The finite selection and tolerance depend on the bounds. Their existence is nonconstructive.

For the massive scalar stress tensor, `Free.row_trials` gives finite scalar feasibility exactly for $0<\delta\le 2m$. `Free.row_rational` proves the countable reduction with Gaussian rational trial values, and `Free.row_separation` proves robust rejection above $2m$. The full [laws, envelope and cluster schedule](https://github.com/rgbeast/TensorWightman/blob/29dc10e95a256338594ace80c7468d945cf5fea1/EXISTENCE.md) remain part of the scalar trial problem.

The physical gap $\delta/2$ needs the normalized stress laws on the target in `StressRows.gap_of_trials`. With the larger five balanced groups of readings through order four, `StressRows.fixed_certificate` transfers the stress laws too. `Free.fixed_saturation` gives physical edge $m$, reduced energy spectrum $[m,\infty)$ and probe mass set $[2m,\infty)$ for all admissible completions matching those five restricted groups.

## Verification

The [Lean client](Contract.lean) uses both the two-component and fixed-row statements with the massive free field. The [combined verifier](../verification/combined.py) checks those uses, seven axiom reports here, all the named results of both tests, and their proof dependencies. See the [instructions](../README.md#reproduction) and the [record](../verification/combined-checks.txt).

The [short note](fixed.pdf) explains the analytic argument and the distinction between threshold and gap data. Rebuild it from [the source](fixed.tex) with `bash probe/build.sh` from the application root. The script uses XeLaTeX, `pdfinfo` and `pdftotext`. It also checks the Lean version in all three page footers.
