# What the Lean proofs establish

This guide follows *Gaussian Two-Means and the Cost of Product Rounds*. All names are in namespace `GaussianRounds` unless another one is given. The [statement listing](logs/statements.log) shows the complete types of the main results and of every definition in them. There are no numerical inputs, simulations or external certificates.

The library has two parts. The first proves Theorem 3 without hypotheses and Theorems 1 and 2 from one named hypothesis. The second is a set of separate analytical reductions for steps of the written proof.

## Main results

| Paper | Lean | Status |
|---|---|---|
| Theorem 1, limits of the largest absolute score, sign score and training gain | `optimization` in [RoundFree](lean/RoundFree.lean) | Proved from `PressureFormula` |
| Theorem 1, attainment by a deterministic procedure with a fixed number of products of one column, and the signs it returns | `optimization` | Proved from the same hypothesis |
| Theorem 1, stability of the direction of that procedure | `optimization`, from `Access.rounds_stable` in [RoundSteady](lean/RoundSteady.lean) | Proved, the second without hypotheses |
| Theorem 1, count of $O(nd)$ real operations | | Written proof |
| Section 3, a unique optimal price with contact at every time, equation (7) | `exists_best`, `best_unique`, `contact_all` | Proved, no hypothesis |
| Section 4, inequality (8) with $\ge$ in place of $>$, for finitely many constant slopes and a smoothed absolute value | `smooth_curved` in [RoundAhead](lean/RoundAhead.lean) | Proved, no hypothesis |
| Section 4, the shape that (8) gives in an interval of constant slope, for the absolute value itself | `swing` in [RoundSwing](lean/RoundSwing.lean) | Proved, no hypothesis |
| Theorem 3, meaning of $A_m$ for procedures | `round_upper`, `round_attained` in [RoundMain](lean/RoundMain.lean) | Proved, no hypothesis |
| Theorem 3, meaning of $G_m$ for procedures that return the direction, equation $G_m=u^2+H_m^2$ | `gain_upper`, `gain_attained` in [RoundTrain](lean/RoundTrain.lean) | Proved, no hypothesis |
| Theorem 3, bounds for procedures that return the centers within the budget | `centers_upper`, `centers_attained` in [RoundReturn](lean/RoundReturn.lean) | Proved, no hypothesis |
| Theorem 3, $m(A-A_m)\to C_u$, $m(u^2+A^2-G_m)\to2AC_u$ and $0<C_u<\infty$, and the same limit with returned centers | `product_rounds` in [RoundReturn](lean/RoundReturn.lean), from `round_loss` and `gain_loss` | Proved, no hypothesis |
| Theorem 2, every near optimum | `near_optima` in [RoundOptima](lean/RoundOptima.lean) | Proved from `PressureFormula` |
| Theorem 2, the limiting law is the only one with these properties | `limit_law` in [RoundShadow](lean/RoundShadow.lean) | Proved from the same hypothesis |
| Section 5, $R(1)=u^2/A$ | `final_width` in [RoundHalf](lean/RoundHalf.lean) | Proved, no hypothesis |
| Section 7, the least test loss of two centers is $d-2/\pi$ | `best_test` in [RoundTest](lean/RoundTest.lean) | Proved, no hypothesis |
| Theorem 2, description (10) of the limiting law by a diffusion | | Written proof |

### The hypothesis

`PressureFormula` in [RoundPressure](lean/RoundPressure.lean) is Theorem 1 of the companion paper *Gaussian projection pursuit with several fitted scores* (Hexagon 2612.05214) for one projection without marks. It gives the free energy of a bounded Lipschitz test of the projections in a random direction. It is a proposition that appears as an assumption of `optimization`, `near_optima` and `limit_law`. It is not an axiom, and nothing in the library proves it. It enters only through bounds that hold for all directions, splits and centers at once.

### How to read the statements

* `Access.Growing n d u` says that $n$ is positive, $d\to\infty$ and $\sqrt{d/n}\to u$. Probabilities are taken under `gmat`, the law of an $n\times d$ matrix of independent standard Gaussians.
* `absScore (X * q)` is $L(q)$, `signScore X s` is $\|\mathbf X^\top s\|/n$ and `trained (rows X) cp cm` is $G(c_+,c_-)$. Orthonormal frames with one column are unit vectors.
* `Access.Stable m P` is the definition of a stable direction in the paper. For independent matrices $\mathbf X,\mathbf X'$ it takes the mean squared distance (`Access.gap`) of the directions returned for $\mathbf X$ and $\rho\mathbf X+\sqrt{1-\rho^2}\,\mathbf X'$, its upper limit in the dimension, and then the limit $\rho\uparrow1$.
* `Rate R` says that $R$ is continuous, concave, nonincreasing and nonnegative on $[0,1]$, positive before one, with integrable reciprocal. `total u R` is $\mathcal F(R)$ in (5), `best u` is $A(u)$, and `Best u R` says that $R$ is a minimizer. `best_gt` proves $A(u)>u$.
* The sign term of $\mathcal F$ is `value R`. It is the limit over grids of a finite backward recursion of logarithmic Gaussian averages. This replaces the partial differential equation and the diffusion of the paper. For each piecewise linear price the recursion is exact.
* `Access.Procedure` is a randomized adaptive procedure. In each round it requests a product with $\mathbf X$ and then one with $\mathbf X^\top$, both of a given width, and it returns a unit vector after `m` rounds. `Access.roundRegion 1 m u` is the region $\mathcal L_{1,m}(u)$ in (3). `roundBest u m` is $A_m$ in (4).
* `splitBest u m` is $H_m$ in (4). A split of a law $\nu$ is given by the conditional mean `s (x 0)` in $[-1,1]$ of the sign $S$ at the observation, which determines both $\mathbb E S$ and $\mathbb E SY$. `Rule` says that the sign is not almost surely constant, and `covar` is the covariance divided by the standard deviation of the sign. `gainBest u m` is $G_m=u^2+H_m^2$.
* `gain_upper` allows any two centers whose difference is a multiple of the returned direction. In `gain_attained` the centers lie on the line through the mean at two fixed distances. A `Fitter` is a procedure that returns two centers as arbitrary measurable functions of its seed and all replies.
* `leading u R` is $C_u$, written with the derivative of $R$, which exists almost everywhere.
* In `near_optima` the limits $o_p(1)$ are written out. For every accuracy $\delta$ there is a tolerance $\varepsilon$ such that, with probability tending to one, the conclusion holds up to $\delta$ for all choices within $\varepsilon$ of the maximum at once. `TopScore` and `TopGain` measure this tolerance from the maximum over the same sample. With tolerance zero they describe exact maximizers.
* `Placed u ν δ X cp cm` collects the claims on the two centers. The vector $q$ points from $c_-$ to $c_+$, every assignment to nearest centers has shares within $\delta$ of one half (`Nearest` allows any choice at ties), $c_\pm$ is within $\delta$ of $\bar X\pm Aq$, $|\bar X^\top q|\le\delta$, and the empirical law of $\mathbf Xq$ is within $\delta$ of $\nu$ in $W_2$.
* `Access.rowLaw (X * q)` is the empirical law of $\mathbf Xq$ and `Access.W2` is the quadratic Wasserstein distance. Both are defined for laws of vectors, here with one coordinate, and `upright` turns a law on the line into such a law.
* `testLoss cp cm` is the expected squared loss of two fixed centers on an independent standard Gaussian vector, and `bestTest d` is its least value. The bound holds for the centers fitted to a sample, whose randomness is separate from the new observation. `Metric.infDist` with `bisector` is the distance of a point to the hyperplane between two centers.
* `LimitLaw u ν` lists the properties of the limiting law. The last one, `gathers`, says that the averages of bounded Lipschitz functions over the projections on every near optimal direction approach the averages under $\nu$.

The procedures, the region of laws and the theorems that connect the two come from the companion paper on projection access (Hexagon 2612.05496). They are proved in its [repository](https://github.com/joshnunley/projection-access). The modules used here are fetched at a pinned commit and rebuilt with this library.

### Order of the proof

| Step | Modules |
|---|---|
| Gaussian averages, the recursion and its derivatives | RoundHeat, RoundTilt, RoundRecur, RoundFlow, RoundOrder, RoundMerge |
| Controlled walks, final signs, and stability of near optimal signs | RoundWalk, RoundTwin, RoundSign, RoundSpread, RoundReach, RoundFeed, RoundSame, RoundChain, RoundFollow |
| Prices, first variation, existence and uniqueness | RoundRate, RoundWedge, RoundVary, RoundTouch, RoundExist |
| Inequality (8), value functions of the backward recursion | RoundTop, RoundSoft, RoundArch, RoundBow, RoundClass |
| Inequality (8), densities of the forward motion, and the inequality at one time | RoundBell, RoundTime, RoundSite |
| Inequality (8) along an interval, and the limit to the absolute value | RoundTally, RoundAhead, RoundSwing |
| Contact at every time | RoundPattern, RoundIdentity, RoundShape |
| Upper bounds over all directions | RoundUpper, RoundSystem, RoundSphere, RoundPressure |
| Stability of the procedures of the companion paper, by running them on two matrices close in operator norm | RoundNudge, RoundBeside, RoundCouple, RoundSteady |
| A displacement that collects the optimum, and its realization by products | RoundGain, RoundLower, RoundOptimum, RoundValue |
| Two free centers, with unequal and rare groups | RoundSkew, RoundUneven, RoundSplit, RoundMinor, RoundFree |
| Theorem 3, loss of every schedule | RoundFinal, RoundAnchor, RoundCells, RoundPaced, RoundCellsLow, RoundLead, RoundRound, RoundLinear, RoundRefine, RoundCoarse, RoundTransfer |
| Theorem 3, a schedule that attains the constant | RoundBlocks, RoundGrid, RoundBridge, RoundPlace, RoundAttain |
| Theorem 3, positivity of the constant and the limit for the absolute score | RoundMoving, RoundCost, RoundMain |
| Unequal groups on every grid, with a loss that does not depend on the grid | RoundSemi, RoundFar, RoundApart, RoundStrict, RoundLopsided, RoundRise |
| Theorem 3, loss of every schedule for any two groups | RoundSkewLoss, RoundSkewRate |
| Theorem 3, splits of a law, the limit for the training gain, and procedures | RoundRule, RoundSkewCost, RoundTrain, RoundReturn |
| Theorem 2, near optimal directions lose no second moment | RoundSparse, RoundKeep, RoundStay |
| Theorem 2, near optimal displacements end close to one path, and near optimal directions have the same averages | RoundReply, RoundSettle, RoundTrail, RoundGather |
| Theorem 2, weak limits of the laws of these paths, their density and support | RoundLimit, RoundFloor, RoundLaw |
| Theorem 2, the final value of the price and the limiting law | RoundGroup, RoundLate, RoundEscort, RoundLoad, RoundWidth, RoundHalf, RoundShadow |
| Theorem 2, convergence in Wasserstein distance | RoundWeak, RoundWass |
| Theorem 2, centers near the largest gain, and their test loss | RoundEven, RoundFit, RoundPlaced, RoundTest |
| Theorem 2, margins of exact fits, and the theorem as one statement | RoundMargin, RoundExact, RoundOptima |

The Lean proof differs from the written one in one respect that matters for a reader. It works on finite grids throughout and uses no stochastic calculus. Near optimal signs are compared directly through `RoundSame`, which gives convergence of their predictions without passing to a limiting diffusion.

### The proof of Theorem 2

The Lean proof reaches the statement of the paper by a partly different route. It uses no stochastic calculus and no description of the limit by a diffusion.

* *Second moments.* In place of Lemma 4, a small group of rows is compared with the same number of extra rows. These can raise the largest score only by a known small amount, so no small group carries a fixed part of the second moment of a near optimal direction (`no_escape`).
* *Uniqueness.* A displacement whose cost nearly meets the duality bound is close in mean square to one linear function of the sign (RoundReply). Near optimal displacements therefore end close to one path, uniformly over the grids. Testing with $|x|$ plus a small multiple of a bounded function, the pressure formula shows that all near optimal directions have nearly the same averages (`Gathers`). The limiting law is the one with these averages.
* *Support.* The law puts no mass in $|x|<R(1)$ and positive mass on every interval outside. The value $R(1)=u^2/A$ follows from a change of time. A nearly optimal sign is played at a slightly different speed, its score is still at most the optimal value, and the derivative in the speed gives the identity. This replaces the martingale identity of Section 5.
* *Centers.* Groups whose share is away from one half lose a fixed amount of contrast by the strict form of the comparison used for Theorem 3 (`skew_strict`). The exact identity for the gain then gives the balance and the positions of the centers (`fit_shape`). The least test loss uses the inequality $(\mathbb E|Z-t|)^2\le t^2+2/\pi$ for a standard Gaussian $Z$ (`fold_sq`).
* *Exact fits.* For the direction, flipping one sign gives the bound of the paper. For two centers, one point changes its group and both centers move by twice its distance divided by $n$. This replaces the refitted centers of the paper and gives the same limit (`stay_gap`). The support of the law gives the matching upper bounds.

### The proof of inequality (8)

The terminal value $|x|$ is replaced by $\lambda^{-1}\log(2\cosh\lambda x)$, with $\lambda$ at least as large as every slope. Let $b$ be the slope of the exponent $m\,v$ in the position $x$, $b_1=b'$, and $z=-b_1'/(2b_1)$. The class `Arch` in [RoundArch](lean/RoundArch.lean) asks for $b_1>0$, bounds on the next two derivatives, $U=z'-b_1\ge0$, and $U'\le zU$ for $x\ge0$. In the notation of the paper $b=mB$, $b_1=mc$ and $U=cJ$, and $z$ is the same. A maximum principle shows that Gaussian averages preserve the class, and powers with exponent at most one preserve it too. Each step of the recursion is one of each. On the forward side, `Bell` in [RoundBell](lean/RoundBell.lean) collects even positive densities $Q$ with $Q'/Q$ decreasing, and $Q''/Q$ increasing for $x\ge0$. It is preserved by the same two operations.

At one time, `Site.main` in [RoundSite](lean/RoundSite.lean) integrates by parts and then compares even functions that are monotone for $x\ge0$ by Chebyshev's inequality. This takes the place of the drift computation for (9) in the paper. `swing` lets $\lambda\to\infty$. The inequality itself is stated for the smoothed terminal value and in the form $\tfrac32(M')^2\le MM''$ whenever $M'\ge0$. The paper has a strict inequality, which the Lean proof of contact does not need. Its consequence, that $\Gamma-\int u^2/R^2$ increases, then decreases, then increases inside an interval of constant slope, is stated for $|x|$.

# Separate analytical reductions

The rest of this guide describes the 22 modules of the first release. Each checks a deterministic step of the written proof, with its inputs as hypotheses. The main results above do not use them, except for the center identities in RoundBalance, RoundCenters and RoundAssigned, the sign flip in RoundFlip and the elementary limits in RoundLimits. The written links named below are now covered by the main results, sometimes by another argument. The exceptions are the diffusion, its martingale identities and the strict form of (8).

In paper notation $d/n\to u^2>0$, $R$ is the minimizing reciprocal price, $k=1/R$, $\gamma=-R'_+$, $M=\Gamma'$, and $c=R(1)$. The letter $m$ denotes a plateau height in §4, mean sign in §6 and round count in §8. All limits of performance in §8 take dimension first. Norms and inner products below can use a general real Hilbert space, including the space of square-integrable random variables with its expectation inner product.

## Pricing and contact, sections 2–5

* [RoundBase](lean/RoundBase.lean) checks (2) on any finite orthogonal resolution. `charge` is the sum of squared norms with weights. `priceSquare` and `duality` use reciprocal weights $k_iR_i=1$. `minCharge` and `dualBound` use $k_i\ge k_0$. The written proof identifies the conditional expectation increments, includes the initial seed projection, and takes the continuous limit. The weak marked-law necessity in (1) and fixed-round input in (3) are external mathematical theorems.
* [RoundSlope](lean/RoundSlope.lean) treats the normalized covariance (9). Here $c=v_{xx}$, $d=cJ_B$ in `remTerm` and $k=M'/(2M)$. `centeredCancellation` retains the term $k cJ$. `slopeDrops` takes $d=J_B$, $r=r_x/c$ and bounds the derivative of $L$ using $cJ_B\le3zJ$. `centeredFlux` and `ratioBounds` handle the two flux identities after substitution and the passage from $0\le F\le wcz$ to $\tau=F/w$. `remExpansion`, `remLower` and `remNonneg` use $0\le\tau\le cz$ to get the lower bound $zJ\tau$. The PDE inequalities, endpoint terms, integration by parts, strict covariance and expectation identities are written.
* [RoundCurvature](lean/RoundCurvature.lean) checks `covarianceGain` from $P>0,W\ge0,D\ge k\ge0$ and $k'=P+W+kD$. `logSlope` differentiates $M'/(2M)$, and `curvature` gives (8). `movingDeriv` and `movingSecond` differentiate $MR^2$ on $R'=-m$. `criticalSlope` forces $M'R=2mM$ at a critical point. `noFlatPeak` gives positive second derivative there.
* [RoundGap](lean/RoundGap.lean) proves `forcedPeak` from continuity, $h(a)=h(b)$, Rolle's theorem and the endpoint bounds. `excludePeak` uses a right-hand slope and the mean value theorem. `excludeAffineGap` combines them with the derivatives and (8). [RoundCrossing](lean/RoundCrossing.lean) links `strictCrossing` to `crossingToContact`. Supply $B=u^2$, $F=M'$, $E=M''$, $P=\operatorname{Cov}(\Phi,H_*/2+R_1)$, $W=\operatorname{Cov}(\Phi,R_0)+\mathbb EG$, $D=\mathbb E(cJ)$. On positive-slope-magnitude gaps supply the signed bounds from the preceding bullet and the derivative identity for $F/(2M)$ when $F>0$. The result excludes such a gap. `initialGap` needs strict increase of $M$ when $R$ is constant. The first variation, regularity of these quantities and terminal constant-interval contradiction are written.
* [RoundContact](lean/RoundContact.lean) uses `contactAt` for (6) and `predictionDensity`, `priceDensity` for the two substitutions from (7). `terminalLower` rearranges the $j$ identity with $j\ge0$ to bound $R$ away from zero. `edgeIdentity` uses $I=\int k$, $j=\int j(t)\,dt$, $A=j+u^2 I$ after the written proof of $j(1-)=0$. `initialPrice` derives $R(0)$. `gapAtShift` computes the absolute shift in (10) with a positive tie at zero. Atomlessness, full support and the law itself use the written diffusion argument.
* [RoundVerification](lean/RoundVerification.lean) checks `combinedResidual` and `weightedGap` after square completion. In the former $B=u^2\int k$, $C=C_k(U)$, $H=\mathbb E SB_1$, $T=\mathbb E SY$, $V=\int\gamma\Gamma_S$, $D_0$ bounds the norm loss from below in the sense $D_0\le D=C_k(U-S^R)$. `controlIdentity` separates the sign error and squared control discrepancy. `wrongSignCost` lower bounds the cost of sign disagreement away from zero. Itô verification, localization, Gronwall and convergence in law or in $W_2$ are written.


## Balance, concentration and centers, sections 6–7

* [RoundBalance](lean/RoundBalance.lean) checks `signMoments` for weights $(1\pm m)/2$ with $a^2=1-m^2,\ a>0$. `derivativeIdentity` and `reflectionProduct` check the final transformations in (12) and (13), using respectively the differentiated objective and the independent-copy product of positive and negative partial first moments. `strictDerivative` takes the written lower bound on the two-copy expression and $0<a\le1$. `uniformImbalance` converts a penalty proportional to $\min(m,1/2)^2$ to a uniform quadratic one. `signTransfer` bounds the change from uncentered to standardized scores. The heat recursion, differentiability, survival and tube probabilities, integration of the derivative and interpolation are written.
* [RoundDeletion](lean/RoundDeletion.lean) treats Lemma 4. In `prefixCharge` the bound on the prefix integral uses the total variance as an upper bound for every residual. `retainedCost` uses $t=r^2<1$, $D=\int_t^1 k$ and the suffix budget $u^2D/(1-t)+\epsilon$. `deletionGap` subtracts the lost integral from the sign price. `excludeLargeProjection` uses $I\ge r^2 k(0)$ and $3\epsilon<u^2 e^2 k(0)$ to force $r<e$. `rowMass` squares the projected-norm bound and `tailCount` counts a finite set with squared entries at least $T$. Conditional Gaussian splitting, Brownian embedding, nets and concentration, the uniform operator estimate (15) and the no-escape conclusion are written.
* [RoundCenters](lean/RoundCenters.lean) checks `assignedRow`, `predictionError` and `affineCenter` for real inner product spaces. `assignedIdentity` uses any two weights adding to one with first and second standardized moments zero and one. [RoundAssigned](lean/RoundAssigned.lean) proves `groupTerms` and `assignmentGain` for the empirical parameters. Supply $b=\bar X$, group sums divided by $n$ equal to $p b+v,w b-v$, $p=(1+m)/2,\ w=1-p$, and $\langle q,v\rangle=ah/2$, which follows directly by writing the signed sum as the difference of group sums. Also $c_+-c_-=r q$. The exact identity includes both penalties. `penaltyBound` controls an individual center when its weight is positive. `testExcess` uses the limiting population absolute first moment in place of the variable $m$. Sorting, rare groups, convergence of the centers and conditional Gaussian risk are written.
* [RoundFlip](lean/RoundFlip.lean) proves `binaryFlip` by comparing norms under a sign flip with $y=\mathbf X^\top s$. For refitting, use $N=n,x=X_i-\bar X,s=s_i$. `movedNorm`, `movedMargin` and `marginNormalize` start from
  $\|Nahq-2sx\|^2\le (N^2-(Nm-2s)^2)h^2$.
  This is the written optimality test after changing one group and reoptimizing both centers, valid with both groups still present. Uniform concentration and sharpness at the support edge use the paper.

## Delayed prediction, section 8

* [RoundTail](lean/RoundTail.lean) checks `tailSummation` on arbitrary nonnegative tail slack $g_i$. `weightedTails` and `strengthenedGrid` use $P_i$ the sum of squared increments from index $i$ onward and $Q_i=u^2(1-t_i)$. Index zero is the seed. At $n=J=m+1$, $P_n=0$ by `finalKnown`. The extra left-hand charge $k_0u^2t_1$ is nonnegative even on grids with repeated dates.
* [RoundLoss](lean/RoundLoss.lean) proves `twoLosses` by finite duality. `initialCorrection` and `standardizedChange` track the initial mass and later variance changes under centering. `relaxSign` uses $a^2\le1$. `twoHalves` combines two half-area estimates for twice the loss. [RoundConverse](lean/RoundConverse.lean) links `gridCharge` directly to `converseGrid`, the discrete reduction for (16). The $U_i,T_i$ in Lean are the orthogonal increments of displacement and sign or standardized sign, through $J$ inclusive. Set $B=\mathbb E B_1 T,\ I=\int k,\ W=\int R\,d\Gamma_T,\ e=W-\sum_iR_i\|T_i\|^2$. The last difference is the second integral sum in (16), with the standardization included. Use $Z=0$ for absolute score or $Z=\eta_u z^2$ for centered score. Supply $2B+u^2 I+W+2Z\le 2A$ from (5) or (14). Extend reciprocal grid weights constantly after the last date. The martingale interpretation including independent bridges and the conditional tail budgets are written.
* [RoundVariation](lean/RoundVariation.lean) proves `massDiff`, `massVariation` for any finite partition with two unit-energy increment families whose squared difference sums to at most $\epsilon^2$, and `trimmedError` for bounded weights. Passing to total variation and applying the qualitative sign convergence are written.
* [RoundTrim](lean/RoundTrim.lean) checks `longMass` for lengths at least $L/m$, `keptSquares` for at most $m+1$ surviving intervals, and `localError` for nonnegative oscillations with bounded sum. In these sums $d_i=\Delta_i$ and the weight named $k_i$ in `keptSquares` is the right derivative $k'_+(t_{i-1})$. [RoundTriangle](lean/RoundTriangle.lean) integrates the two linear slopes in `risingArea`, `fallingArea`, `pairedAreas` and bounds a larger integrable function in `risingBound`. `coarseCoefficient` in RoundConverse combines both half estimates with the finite Cauchy bound. Mesh convergence, replacing measures, controlling coefficient variation and sending $m,L,\delta$ to their respective limits in order are written.
* [RoundShift](lean/RoundShift.lean) defines `forwardScale` as $\sqrt{e/d}$ for current length $d>0$, next length $e\ge0$. `shiftedMass`, `geometricStep` and `stepCovariance` use $\|x\|^2=u^2d$, $\langle S,x\rangle=u^2 d\bar k$. `partialNorm` and `suffixCost` sum orthogonal increments. The stochastic integral identities are written.
* [RoundSchedule](lean/RoundSchedule.lean) defines `delayed`, computes `delayedInner` and proves `signedLoss` from $A=B+u^2\sum\bar k_j\Delta_j$, $B=\mathbb E SB_1$. Index $i=0,\ldots,J-1$ uses $d_i=\Delta_{i+1}$, $d_J=0$. For `delayedBudget` reindex each suffix beginning at step $j$ with local length $n=J-j+1$, $d_i=\Delta_{j+i}$, $t_i=t_{j+i}$ through the last actual date, and repeat time one at index $n$. This gives error $u^2(1-t_j)$, including the total at $j=1$. Supply zero vectors beyond the suffix. In this construction the original Brownian bridges are seed variables. The proof of the bound uses unconditional orthogonality. Predictor measurability and simulation to fixed tolerance use the written realization argument.
* [RoundTaper](lean/RoundTaper.lean) proves `splitStep` and `scheduleCost`, `adjacentNorms` by reverse triangle inequality and `taperBound` assuming squared changes of square roots at most $C/J^3$ and bounded average prices. `densityBound` is the pointwise square lower bound for $\int k'/f$, with $g=\sqrt{k'}$ and $c=\int g$. Smooth approximation, tapering and the energy limit are written.
* [RoundLimits](lean/RoundLimits.lean) checks `lengthRatio`, `oneMore`, `gainLimit` and `explicitCenters`. From $H_m\to A$ and $m(A-H_m)\to C_u$ the squared loss has coefficient $2AC_u$. For the last theorem supply the free-direction gain sequence $G$, an intermediate gain $Q$ between $G_n$ and $G_{n+1}$ at $n+1$ rounds and $V=u^2+A^2$. The squeeze also applies separately to upper and achievable envelopes. It assumes the free-direction equivalent and makes no assertion of exact fixed-round equality when centers must be returned.
