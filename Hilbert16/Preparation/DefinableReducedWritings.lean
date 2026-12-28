import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Hilbert16.Preparation.CompactAnalyticDefinability
import Hilbert16.Preparation.DefinableArithmetic
import Hilbert16.Preparation.DefinableComposition
import Hilbert16.Preparation.DefinableCoordinates
import Hilbert16.Preparation.DefinableFunctions
import Hilbert16.Preparation.DefinableLogic
import Hilbert16.Preparation.DefinablePolynomialFamilies
import Hilbert16.Preparation.DefinableRationalPowers
import Hilbert16.Preparation.DefinableReciprocal
import Hilbert16.Preparation.DefinableRestriction
import Hilbert16.Preparation.DerivativeDefinability
import Hilbert16.Preparation.LocalAnalyticDefinability
import Hilbert16.Preparation.PreparedCellPartitions
import Hilbert16.Preparation.PreparedPairComparability
import Hilbert16.Preparation.SetCellRefinement
import Hilbert16.Preparation.Statements
/-!
# Definable reduced writings and preparation upgrade

This file defines `DefinableReducedWriting`, matching the structure of
`Hilbert16.SetCells.Reduced.Writing (GloballySubanalyticOn univ)`, together
with its intermediate refinements `CloseReducedWriting` (adding strict side and
center closeness) and `CubeReducedWriting` (normalizing monomial arguments into
`argumentCube M`).

We establish the algebraic closure of `GloballySubanalyticOn univ`, the basic
operations on `DefinableReducedWriting` (`restrict`, `congr`, `collapse`, and
affine `recenter`), and the final upgrade `CubeReducedWriting.exists_prepared_cover`
which uses `analyticCellRefinement_of_compatibleAnalyticCellDecomposition` to
upgrade any `CubeReducedWriting` to a finite definable cover by `PreparedFamily`s.
-/

noncomputable section

namespace Hilbert16.Preparation

open Set

/-- Distance of the last coordinate to a center function on the base. -/
def writingDist {n : ℕ} (θ : Space n → ℝ) (z : Space (n + 1)) : ℝ :=
  |z (Fin.last n) - θ (Fin.init z)|

/-- Monomial arguments in `writingDist θ z`. -/
def writingMonoArgs {n M : ℕ} (θ : Space n → ℝ) (c : Fin M → Space n → ℝ)
    (q : Fin M → ℚ) (z : Space (n + 1)) : Space M :=
  fun j => c j (Fin.init z) * writingDist θ z ^ (q j : ℝ)

theorem writingDist_nonneg {n : ℕ} (θ : Space n → ℝ) (z : Space (n + 1)) :
    0 ≤ writingDist θ z :=
  abs_nonneg _

theorem writingMonoArgs_append {n a b : ℕ} (θ : Space n → ℝ)
    (c : Fin a → Space n → ℝ) (c' : Fin b → Space n → ℝ)
    (q : Fin a → ℚ) (q' : Fin b → ℚ) (z : Space (n + 1)) :
    writingMonoArgs θ (Fin.append c c') (Fin.append q q') z =
      Fin.append (writingMonoArgs θ c q z) (writingMonoArgs θ c' q' z) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp [writingMonoArgs]
  · simp [writingMonoArgs]

/-- A prepared reduced writing of `f` on `C` with globally subanalytic base data.
Matches `Hilbert16.SetCells.Reduced.Writing (GloballySubanalyticOn univ) C f`. -/
structure DefinableReducedWriting {n : ℕ} (C : Set (Space (n + 1)))
    (f : Space (n + 1) → ℝ) where
  θ : Space n → ℝ
  A : Space n → ℝ
  r : ℚ
  M : ℕ
  c : Fin M → Space n → ℝ
  q : Fin M → ℚ
  V : Space M → ℝ
  O : Set (Space M)
  hθ : GloballySubanalyticOn univ θ
  hA : GloballySubanalyticOn univ A
  hc : ∀ j, GloballySubanalyticOn univ (c j)
  hO : IsOpen O
  hV : AnalyticOnNhd ℝ V O
  hVpos : ∀ v ∈ O, 0 < V v
  hbdd : Bornology.IsBounded (writingMonoArgs θ c q '' C)
  hclosure : closure (writingMonoArgs θ c q '' C) ⊆ O
  hcenter : (∀ z ∈ C, z (Fin.last n) ≠ θ (Fin.init z)) ∨ (r = 0 ∧ ∀ j, q j = 0)
  heq : ∀ z ∈ C, f z =
    A (Fin.init z) * writingDist θ z ^ (r : ℝ) * V (writingMonoArgs θ c q z)

/-- A `DefinableReducedWriting` equipped with a strict side `s ∈ {1, -1}` and
the `centerClose` condition required by `PreparedFamily`. -/
structure CloseReducedWriting {n : ℕ} (C : Set (Space (n + 1)))
    (f : Space (n + 1) → ℝ) extends DefinableReducedWriting C f where
  s : ℝ
  hs : s = 1 ∨ s = -1
  hsign : ∀ z ∈ C, 0 < s * (z (Fin.last n) - θ (Fin.init z))
  hclose : (∀ p ∈ parameterBase C, θ p = 0) ∨
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ z ∈ C, |z (Fin.last n) - θ (Fin.init z)| < ε * |z (Fin.last n)|

/-- A reduced writing whose monomial arguments are normalized into `argumentCube M`
with an analytic positive unit on an open neighborhood of `argumentCube M`. -/
structure CubeReducedWriting {n : ℕ} (C : Set (Space (n + 1)))
    (f : Space (n + 1) → ℝ) where
  θ : Space n → ℝ
  s : ℝ
  A : Space n → ℝ
  r : ℚ
  M : ℕ
  c : Fin M → Space n → ℝ
  q : Fin M → ℚ
  V : Space M → ℝ
  O : Set (Space M)
  hθ : GloballySubanalyticOn univ θ
  hs : s = 1 ∨ s = -1
  hsign : ∀ z ∈ C, 0 < s * (z (Fin.last n) - θ (Fin.init z))
  hclose : (∀ p ∈ parameterBase C, θ p = 0) ∨
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ z ∈ C, |z (Fin.last n) - θ (Fin.init z)| < ε * |z (Fin.last n)|
  hA : GloballySubanalyticOn univ A
  hc : ∀ j, GloballySubanalyticOn univ (c j)
  hO : IsOpen O
  hcube : argumentCube M ⊆ O
  hV : AnalyticOnNhd ℝ V O
  hVpos : ∀ v ∈ O, 0 < V v
  hbdd : ∀ z ∈ C, writingMonoArgs θ c q z ∈ argumentCube M
  heq : ∀ z ∈ C, f z =
    A (Fin.init z) * writingDist θ z ^ (r : ℝ) * V (writingMonoArgs θ c q z)

/-! ### Algebraic closure of `GloballySubanalyticOn univ` -/

theorem GloballySubanalyticOn.neg_on {n : ℕ} {B : Set (Space n)} {f : Space n → ℝ}
    (hf : GloballySubanalyticOn B f) (hB : GloballySubanalytic B) :
    GloballySubanalyticOn B (fun x => -f x) :=
  ((GloballySubanalyticOn.const hB (-1)).mul hf hB).congr
    (fun x _ => by simp only [neg_one_mul])

theorem GloballySubanalyticOn.ite_univ {n : ℕ} {T : Set (Space n)}
    (hT : GloballySubanalytic T) {f g : Space n → ℝ}
    (hf : GloballySubanalyticOn univ f) (hg : GloballySubanalyticOn univ g)
    [DecidablePred (· ∈ T)] :
    GloballySubanalyticOn univ (fun x => if x ∈ T then f x else g x) := by
  have hfT : GloballySubanalyticOn T f := hf.mono hT (subset_univ T)
  have hgTc : GloballySubanalyticOn Tᶜ g := hg.mono hT.compl (subset_univ Tᶜ)
  unfold GloballySubanalyticOn at hfT hgTc ⊢
  convert hfT.union hgTc using 1
  ext z
  simp only [mem_ofPred_eq, mem_univ, true_and, mem_union, mem_compl_iff]
  by_cases hz : Fin.init z ∈ T <;> simp [hz]

theorem GloballySubanalyticOn.abs_on {n : ℕ} {B : Set (Space n)} {f : Space n → ℝ}
    (hf : GloballySubanalyticOn B f) (hB : GloballySubanalytic B) :
    GloballySubanalyticOn B (fun x => |f x|) := by
  classical
  have hle : GloballySubanalytic {x | x ∈ B ∧ f x ≤ 0} := hf.sublevel_nonpos
  have hgt : GloballySubanalytic {x | x ∈ B ∧ 0 < f x} := hf.positive
  have h1 : GloballySubanalyticOn {x | x ∈ B ∧ f x ≤ 0} (fun x => -f x) :=
    (hf.neg_on hB).mono hle (fun _ hx => hx.1)
  have h2 : GloballySubanalyticOn {x | x ∈ B ∧ 0 < f x} f :=
    hf.mono hgt (fun _ hx => hx.1)
  unfold GloballySubanalyticOn at h1 h2 ⊢
  convert h1.union h2 using 1
  ext z
  simp only [mem_ofPred_eq, mem_union]
  rcases le_or_gt (f (Fin.init z)) 0 with h | h
  · have hnot : ¬ 0 < f (Fin.init z) := not_lt.mpr h
    simp [h, hnot, abs_of_nonpos h]
  · have hnot : ¬ f (Fin.init z) ≤ 0 := not_le.mpr h
    simp [h, hnot, abs_of_pos h]

/-- Modify a function to be `1` where it is nonpositive, so it is positive everywhere
and agrees with `f` wherever `0 < f x`. -/
def posModify {n : ℕ} (f : Space n → ℝ) (x : Space n) : ℝ :=
  if 0 < f x then f x else 1

theorem posModify_pos {n : ℕ} (f : Space n → ℝ) (x : Space n) :
    0 < posModify f x := by
  unfold posModify
  split_ifs with h
  · exact h
  · exact zero_lt_one

theorem posModify_eq_of_pos {n : ℕ} {f : Space n → ℝ} {x : Space n}
    (hx : 0 < f x) : posModify f x = f x := by
  simp [posModify, hx]

theorem GloballySubanalyticOn.posModify_univ {n : ℕ} {f : Space n → ℝ}
    (hf : GloballySubanalyticOn univ f) :
    GloballySubanalyticOn univ (posModify f) := by
  classical
  have hT : GloballySubanalytic {x : Space n | 0 < f x} := by
    simpa only [mem_univ, true_and] using hf.positive
  exact GloballySubanalyticOn.ite_univ hT hf
    (GloballySubanalyticOn.const GloballySubanalytic.univ 1)

theorem GloballySubanalyticOn.comp_init {n : ℕ} {C : Set (Space (n + 1))}
    {g : Space n → ℝ} (hC : GloballySubanalytic C)
    (hg : GloballySubanalyticOn univ g) :
    GloballySubanalyticOn C (fun z => g (Fin.init z)) := by
  have hinit (j : Fin n) : GloballySubanalyticOn C (fun z => (Fin.init z) j) := by
    refine (GloballySubanalyticOn.coordinate hC j.castSucc).congr (fun z _ => ?_)
    simp only [Fin.init_def]
  exact hg.comp hC Fin.init hinit (fun _ _ => mem_univ _)

theorem GloballySubanalyticOn.writingDist {n : ℕ} {C : Set (Space (n + 1))}
    {θ : Space n → ℝ} (hC : GloballySubanalytic C)
    (hθ : GloballySubanalyticOn univ θ) :
    GloballySubanalyticOn C (writingDist θ) := by
  have hlast : GloballySubanalyticOn C (fun z => z (Fin.last n)) :=
    GloballySubanalyticOn.coordinate hC (Fin.last n)
  have hθC : GloballySubanalyticOn C (fun z => θ (Fin.init z)) :=
    hθ.comp_init hC
  exact (hlast.sub hθC hC).abs_on hC

theorem DefinableReducedWriting.monoArgs_definable {n : ℕ}
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : DefinableReducedWriting C f) (hC : GloballySubanalytic C) (j : Fin W.M) :
    GloballySubanalyticOn C (fun z => writingMonoArgs W.θ W.c W.q z j) := by
  have hcC : GloballySubanalyticOn C (fun z => W.c j (Fin.init z)) :=
    (W.hc j).comp_init hC
  rcases W.hcenter with hne | ⟨_, hq⟩
  · have hd : GloballySubanalyticOn C (writingDist W.θ) :=
      GloballySubanalyticOn.writingDist hC W.hθ
    have hdpos : ∀ z ∈ C, 0 < writingDist W.θ z :=
      fun z hz => abs_pos.mpr (sub_ne_zero.mpr (hne z hz))
    exact hcC.mul (hd.rpow_rat_of_pos hC hdpos (W.q j)) hC
  · refine hcC.congr (fun z _ => ?_)
    simp only [writingMonoArgs, hq j, Rat.cast_zero, Real.rpow_zero, mul_one]

theorem DefinableReducedWriting.dist_rpow_definable {n : ℕ}
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : DefinableReducedWriting C f) (hC : GloballySubanalytic C) :
    GloballySubanalyticOn C (fun z => writingDist W.θ z ^ (W.r : ℝ)) := by
  rcases W.hcenter with hne | ⟨hr, _⟩
  · have hd : GloballySubanalyticOn C (writingDist W.θ) :=
      GloballySubanalyticOn.writingDist hC W.hθ
    have hdpos : ∀ z ∈ C, 0 < writingDist W.θ z :=
      fun z hz => abs_pos.mpr (sub_ne_zero.mpr (hne z hz))
    exact hd.rpow_rat_of_pos hC hdpos W.r
  · refine (GloballySubanalyticOn.const hC 1).congr (fun z _ => ?_)
    simp only [hr, Rat.cast_zero, Real.rpow_zero]

/-- Any function analytic near a compact set `K` is globally subanalytic on a
globally subanalytic superset `E ⊇ K`. -/
theorem IsCompact.exists_globallySubanalytic_superset_globallySubanalyticOn {m : ℕ}
    {K : Set (Space m)} (hK : IsCompact K) {f : Space m → ℝ}
    (hf : AnalyticOnNhd ℝ f K) :
    ∃ E : Set (Space m), K ⊆ E ∧ GloballySubanalytic E ∧ GloballySubanalyticOn E f := by
  classical
  have hlocal (b : K) : ∃ c : ℝ, 0 < c ∧
      GloballySubanalytic {x : Space m | ∀ j, |x j - b.val j| ≤ c} ∧
      GloballySubanalyticOn {x : Space m | ∀ j, |x j - b.val j| ≤ c} f := by
    obtain ⟨c, hc, _hsub, hBdef, hfdef⟩ :=
      exists_common_globallySubanalyticOn_cube b.val (fun _ : Fin 1 => f)
        (fun _ => hf b.val b.property) Set.univ Filter.univ_mem
    exact ⟨c, hc, hBdef, hfdef 0⟩
  choose c hc hBdef hfdef using hlocal
  let B : K → Set (Space m) := fun b => {x | ∀ j, |x j - b.val j| ≤ c b}
  let U : K → Set (Space m) := fun b => {x | ∀ j, |x j - b.val j| < c b}
  have hU (b : K) : IsOpen (U b) := by
    have hcoord (j : Fin m) : IsOpen {x : Space m | |x j - b.val j| < c b} :=
      isOpen_lt (((continuous_apply j).sub continuous_const).abs) continuous_const
    convert isOpen_iInter_of_finite hcoord using 1
    ext x
    simp only [U, mem_ofPred_eq, mem_iInter]
  have hcover : K ⊆ ⋃ b : K, U b := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    intro j
    simpa only [sub_self, abs_zero] using hc ⟨x, hx⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hcover
  let I := {b : K // b ∈ t}
  let E : Set (Space m) := ⋃ i : I, B i.val
  have hKE : K ⊆ E := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact Set.mem_iUnion.mpr ⟨⟨b, hb⟩, fun j => (hxb j).le⟩
  have hEdef : GloballySubanalytic E :=
    GloballySubanalytic.iUnion (fun i : I => hBdef i.val)
  have hfE : GloballySubanalyticOn E f := by
    change GloballySubanalytic {z : Space (m + 1) | Fin.init z ∈ E ∧
      z (Fin.last m) = f (Fin.init z)}
    have hgraph : {z : Space (m + 1) | Fin.init z ∈ E ∧
        z (Fin.last m) = f (Fin.init z)} =
        ⋃ i : I, {z : Space (m + 1) | Fin.init z ∈ B i.val ∧
          z (Fin.last m) = f (Fin.init z)} := by
      ext z
      simp only [E, mem_ofPred_eq, mem_iUnion, exists_and_right]
    rw [hgraph]
    exact GloballySubanalytic.iUnion (fun i : I => hfdef i.val)
  exact ⟨E, hKE, hEdef, hfE⟩

theorem DefinableReducedWriting.unit_comp_monoArgs_definable {n : ℕ}
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : DefinableReducedWriting C f) (hC : GloballySubanalytic C) :
    GloballySubanalyticOn C (fun z => W.V (writingMonoArgs W.θ W.c W.q z)) := by
  let K : Set (Space W.M) := closure (writingMonoArgs W.θ W.c W.q '' C)
  have hK : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure W.hbdd.closure
  obtain ⟨E, hKE, _hEdef, hVE⟩ :=
    IsCompact.exists_globallySubanalytic_superset_globallySubanalyticOn hK (W.hV.mono W.hclosure)
  exact hVE.comp hC (writingMonoArgs W.θ W.c W.q) (W.monoArgs_definable hC)
    (fun z hz => hKE (subset_closure (mem_image_of_mem _ hz)))

/-- A function with a `DefinableReducedWriting` on a globally subanalytic set `C`
is globally subanalytic on `C`. -/
theorem DefinableReducedWriting.globallySubanalyticOn {n : ℕ}
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : DefinableReducedWriting C f) (hC : GloballySubanalytic C) :
    GloballySubanalyticOn C f :=
  (((W.hA.comp_init hC).mul (W.dist_rpow_definable hC) hC).mul
    (W.unit_comp_monoArgs_definable hC) hC).congr (fun z hz => (W.heq z hz).symm)

theorem GloballySubanalyticOn.of_Space_zero (f : Space 0 → ℝ) :
    GloballySubanalyticOn univ f :=
  (GloballySubanalyticOn.const GloballySubanalytic.univ (f 0)).congr
    (fun x _ => congrArg f (Subsingleton.elim 0 x))

theorem GloballySubanalyticOn.of_finite_cover {n : ℕ} {ι : Type*} [Fintype ι]
    {C : ι → Set (Space n)} {f : Space n → ℝ}
    (hcov : ∀ x, ∃ i, x ∈ C i)
    (hf : ∀ i, GloballySubanalyticOn (C i) f) :
    GloballySubanalyticOn univ f := by
  change GloballySubanalytic {z : Space (n + 1) | Fin.init z ∈ univ ∧
    z (Fin.last n) = f (Fin.init z)}
  have hgraph : {z : Space (n + 1) | Fin.init z ∈ univ ∧
      z (Fin.last n) = f (Fin.init z)} =
      ⋃ i : ι, {z : Space (n + 1) | Fin.init z ∈ C i ∧
        z (Fin.last n) = f (Fin.init z)} := by
    ext z
    simp only [mem_ofPred_eq, mem_univ, true_and, mem_iUnion]
    exact ⟨fun h => let ⟨i, hi⟩ := hcov (Fin.init z); ⟨i, hi, h⟩,
      fun ⟨_, _, h⟩ => h⟩
  rw [hgraph]
  exact GloballySubanalytic.iUnion hf

/-! ### Boundedness and analyticity helpers for pullbacks -/

theorem isBounded_of_coord_le {m : ℕ} {S : Set (Space m)} (K : ℝ)
    (h : ∀ v ∈ S, ∀ j, |v j| ≤ K) : Bornology.IsBounded S := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Space m)]
  refine ⟨max K 0, fun v hv => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).mpr (fun j => ?_)
  rw [Real.norm_eq_abs]
  exact le_trans (h v hv j) (le_max_left _ _)

theorem exists_coord_bound {m : ℕ} {S : Set (Space m)} (hS : Bornology.IsBounded S) :
    ∃ K : ℝ, ∀ v ∈ S, ∀ j, |v j| ≤ K := by
  obtain ⟨K, hK⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space m)).mp hS
  refine ⟨K, fun v hv j => ?_⟩
  have hv' := hK hv
  rw [Metric.mem_closedBall, dist_zero_right] at hv'
  have := norm_le_pi_norm v j
  rw [Real.norm_eq_abs] at this
  linarith

theorem analyticAt_rpow_const_of_pos {m : ℕ} {f : Space m → ℝ} {v : Space m}
    (hf : AnalyticAt ℝ f v) (hpos : 0 < f v) (r : ℝ) :
    AnalyticAt ℝ (fun w => f w ^ r) v := by
  have h1 : AnalyticAt ℝ (fun w => Real.log (f w)) v := (analyticAt_log hpos).comp hf
  have h := (h1.mul (analyticAt_const (v := r))).rexp'
  refine h.congr ?_
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hpos)] with w hw
  rw [Real.rpow_def_of_pos hw]
  rfl

/-- First block of coordinates on `Space (a + b)`. -/
def leftBlock {a b : ℕ} (v : Space (a + b)) : Space a :=
  fun i => v (Fin.castAdd b i)

/-- Second block of coordinates on `Space (a + b)`. -/
def rightBlock {a b : ℕ} (v : Space (a + b)) : Space b :=
  fun j => v (Fin.natAdd a j)

def leftBlockCLM (a b : ℕ) : Space (a + b) →L[ℝ] Space a :=
  ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (Fin.castAdd b i))

def rightBlockCLM (a b : ℕ) : Space (a + b) →L[ℝ] Space b :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (Fin.natAdd a j))

@[simp] theorem leftBlock_append {a b : ℕ} (u : Space a) (w : Space b) :
    leftBlock (Fin.append u w) = u := by
  funext i
  simp [leftBlock]

@[simp] theorem rightBlock_append {a b : ℕ} (u : Space a) (w : Space b) :
    rightBlock (Fin.append u w) = w := by
  funext j
  simp [rightBlock]

/-! ### Basic operations on `DefinableReducedWriting` -/

/-- Restrict a `DefinableReducedWriting` to a subset. -/
def DefinableReducedWriting.restrict {n : ℕ} {C D : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : DefinableReducedWriting C f) (hDC : D ⊆ C) :
    DefinableReducedWriting D f where
  θ := W.θ
  A := W.A
  r := W.r
  M := W.M
  c := W.c
  q := W.q
  V := W.V
  O := W.O
  hθ := W.hθ
  hA := W.hA
  hc := W.hc
  hO := W.hO
  hV := W.hV
  hVpos := W.hVpos
  hbdd := W.hbdd.subset (image_mono hDC)
  hclosure := (closure_mono (image_mono hDC)).trans W.hclosure
  hcenter := W.hcenter.imp (fun h z hz => h z (hDC hz)) id
  heq := fun z hz => W.heq z (hDC hz)

/-- Restrict a `CloseReducedWriting` to a subset. -/
def CloseReducedWriting.restrict {n : ℕ} {C D : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : CloseReducedWriting C f) (hDC : D ⊆ C) :
    CloseReducedWriting D f where
  toDefinableReducedWriting := W.toDefinableReducedWriting.restrict hDC
  s := W.s
  hs := W.hs
  hsign := fun z hz => W.hsign z (hDC hz)
  hclose := by
    rcases W.hclose with h0 | ⟨ε, hε0, hε1, hcl⟩
    ·refine Or.inl (fun p ⟨t, ht⟩ => h0 p ⟨t, hDC ht⟩)
    · exact Or.inr ⟨ε, hε0, hε1, fun z hz => hcl z (hDC hz)⟩

/-- Restrict a `CubeReducedWriting` to a subset. -/
def CubeReducedWriting.restrict {n : ℕ} {C D : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : CubeReducedWriting C f) (hDC : D ⊆ C) :
    CubeReducedWriting D f where
  θ := W.θ
  s := W.s
  A := W.A
  r := W.r
  M := W.M
  c := W.c
  q := W.q
  V := W.V
  O := W.O
  hθ := W.hθ
  hs := W.hs
  hsign := fun z hz => W.hsign z (hDC hz)
  hclose := by
    rcases W.hclose with h0 | ⟨ε, hε0, hε1, hcl⟩
    · refine Or.inl (fun p ⟨t, ht⟩ => h0 p ⟨t, hDC ht⟩)
    · exact Or.inr ⟨ε, hε0, hε1, fun z hz => hcl z (hDC hz)⟩
  hA := W.hA
  hc := W.hc
  hO := W.hO
  hcube := W.hcube
  hV := W.hV
  hVpos := W.hVpos
  hbdd := fun z hz => W.hbdd z (hDC hz)
  heq := fun z hz => W.heq z (hDC hz)

/-- Replace the center of a `DefinableReducedWriting` by an everywhere-equal function
on the domain when `θ` agrees with `θ'` on `Fin.init '' C`. -/
def DefinableReducedWriting.replaceCenter {n : ℕ} {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : DefinableReducedWriting C f)
    (θ' : Space n → ℝ) (hθ' : GloballySubanalyticOn univ θ')
    (heqθ : ∀ z ∈ C, W.θ (Fin.init z) = θ' (Fin.init z)) :
    DefinableReducedWriting C f where
  θ := θ'
  A := W.A
  r := W.r
  M := W.M
  c := W.c
  q := W.q
  V := W.V
  O := W.O
  hθ := hθ'
  hA := W.hA
  hc := W.hc
  hO := W.hO
  hV := W.hV
  hVpos := W.hVpos
  hbdd := by
    have himg : writingMonoArgs θ' W.c W.q '' C = writingMonoArgs W.θ W.c W.q '' C := by
      refine image_congr (fun z hz => funext fun j => ?_)
      simp only [writingMonoArgs, writingDist, heqθ z hz]
    rw [himg]
    exact W.hbdd
  hclosure := by
    have himg : writingMonoArgs θ' W.c W.q '' C = writingMonoArgs W.θ W.c W.q '' C := by
      refine image_congr (fun z hz => funext fun j => ?_)
      simp only [writingMonoArgs, writingDist, heqθ z hz]
    rw [himg]
    exact W.hclosure
  hcenter := W.hcenter.imp (fun h z hz => by rw [← heqθ z hz]; exact h z hz) id
  heq := fun z hz => by
    have hargs : writingMonoArgs θ' W.c W.q z = writingMonoArgs W.θ W.c W.q z := by
      funext j
      simp only [writingMonoArgs, writingDist, heqθ z hz]
    have hd : writingDist θ' z = writingDist W.θ z := by
      simp only [writingDist, heqθ z hz]
    rw [hargs, hd]
    exact W.heq z hz

@[simp] theorem DefinableReducedWriting.restrict_θ {n : ℕ}
    {C D : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : DefinableReducedWriting C f) (hDC : D ⊆ C) :
    (W.restrict hDC).θ = W.θ := rfl

@[simp] theorem DefinableReducedWriting.replaceCenter_θ {n : ℕ}
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : DefinableReducedWriting C f) (θ' : Space n → ℝ)
    (hθ' : GloballySubanalyticOn univ θ')
    (heqθ : ∀ z ∈ C, W.θ (Fin.init z) = θ' (Fin.init z)) :
    (W.replaceCenter θ' hθ' heqθ).θ = θ' := rfl

/-- Collapse a `DefinableReducedWriting` on a graph `z_n = φ (Fin.init z)` to a
writing with zero exponents around any new center `θ'`. -/
def DefinableReducedWriting.collapse {n : ℕ} {C : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : DefinableReducedWriting C f)
    {φ : Space n → ℝ} (hφ : GloballySubanalyticOn univ φ)
    (hgraph : ∀ z ∈ C, z (Fin.last n) = φ (Fin.init z))
    {θ' : Space n → ℝ} (hθ' : GloballySubanalyticOn univ θ') :
    DefinableReducedWriting C f :=
  let g : Space n → ℝ := fun x => |φ x - W.θ x|
  have hg : GloballySubanalyticOn univ g :=
    (hφ.sub W.hθ GloballySubanalytic.univ).abs_on GloballySubanalytic.univ
  let ĝ : Space n → ℝ := posModify g
  have hĝ : GloballySubanalyticOn univ ĝ := hg.posModify_univ
  have hĝpos : ∀ x, 0 < ĝ x := posModify_pos g
  have hpow : ∀ z ∈ C, ∀ e : ℚ, (e = W.r ∨ ∃ j, e = W.q j) →
      writingDist W.θ z ^ (e : ℝ) = ĝ (Fin.init z) ^ (e : ℝ) := by
    intro z hz e he
    have hd : writingDist W.θ z = g (Fin.init z) := by
      simp only [writingDist, g, hgraph z hz]
    by_cases hpos : 0 < g (Fin.init z)
    · rw [hd]
      exact congrArg (fun t : ℝ => t ^ (e : ℝ)) (posModify_eq_of_pos hpos).symm
    · have h0 : g (Fin.init z) = 0 := le_antisymm (not_lt.mp hpos) (abs_nonneg _)
      rcases W.hcenter with hne | ⟨hr, hq⟩
      · exfalso
        apply hne z hz
        rw [hgraph z hz]
        exact sub_eq_zero.mp (abs_eq_zero.mp h0)
      · have he0 : e = 0 := by
          rcases he with rfl | ⟨j, rfl⟩
          · exact hr
          · exact hq j
        simp [he0]
  { θ := θ'
    A := fun x => W.A x * ĝ x ^ (W.r : ℝ)
    r := 0
    M := W.M
    c := fun j x => W.c j x * ĝ x ^ (W.q j : ℝ)
    q := fun _ => 0
    V := W.V
    O := W.O
    hθ := hθ'
    hA := W.hA.mul (hĝ.rpow_rat_of_pos GloballySubanalytic.univ
      (fun x _ => hĝpos x) W.r) GloballySubanalytic.univ
    hc := fun j => (W.hc j).mul (hĝ.rpow_rat_of_pos GloballySubanalytic.univ
      (fun x _ => hĝpos x) (W.q j)) GloballySubanalytic.univ
    hO := W.hO
    hV := W.hV
    hVpos := W.hVpos
    hbdd := by
      have himg : writingMonoArgs θ' (fun j x => W.c j x * ĝ x ^ (W.q j : ℝ))
          (fun _ => 0) '' C = writingMonoArgs W.θ W.c W.q '' C := by
        refine image_congr (fun z hz => funext fun j => ?_)
        simp only [writingMonoArgs, Rat.cast_zero, Real.rpow_zero, mul_one]
        rw [hpow z hz _ (Or.inr ⟨j, rfl⟩)]
      rw [himg]
      exact W.hbdd
    hclosure := by
      have himg : writingMonoArgs θ' (fun j x => W.c j x * ĝ x ^ (W.q j : ℝ))
          (fun _ => 0) '' C = writingMonoArgs W.θ W.c W.q '' C := by
        refine image_congr (fun z hz => funext fun j => ?_)
        simp only [writingMonoArgs, Rat.cast_zero, Real.rpow_zero, mul_one]
        rw [hpow z hz _ (Or.inr ⟨j, rfl⟩)]
      rw [himg]
      exact W.hclosure
    hcenter := Or.inr ⟨rfl, fun _ => rfl⟩
    heq := fun z hz => by
      rw [W.heq z hz, hpow z hz _ (Or.inl rfl)]
      have hargs : writingMonoArgs W.θ W.c W.q z =
          writingMonoArgs θ' (fun j x => W.c j x * ĝ x ^ (W.q j : ℝ))
            (fun _ => 0) z := by
        funext j
        simp only [writingMonoArgs, Rat.cast_zero, Real.rpow_zero, mul_one]
        rw [hpow z hz _ (Or.inr ⟨j, rfl⟩)]
      rw [hargs]
      simp }

/-- Factorization of `writingDist W.θ z` around a new center `θ'`. -/
structure DefinableDistFactor {n : ℕ} (D : Set (Space (n + 1)))
    (d : Space (n + 1) → ℝ) (θ' : Space n → ℝ) where
  lam : Space n → ℝ
  s : ℚ
  M : ℕ
  c : Fin M → Space n → ℝ
  q : Fin M → ℚ
  E : Space M → ℝ
  O : Set (Space M)
  hlam : GloballySubanalyticOn univ lam
  hlampos : ∀ x, 0 < lam x
  hc : ∀ j, GloballySubanalyticOn univ (c j)
  hO : IsOpen O
  hE : AnalyticOnNhd ℝ E O
  hEpos : ∀ v ∈ O, 0 < E v
  hbdd : Bornology.IsBounded (writingMonoArgs θ' c q '' D)
  hclosure : closure (writingMonoArgs θ' c q '' D) ⊆ O
  heq : ∀ z ∈ D, d z =
    lam (Fin.init z) * writingDist θ' z ^ (s : ℝ) * E (writingMonoArgs θ' c q z)

/-- Affine distance factorization `d z = lam (Fin.init z) * writingDist θ' z ^ s * (α + β * u)`. -/
def DefinableDistFactor.affine {n : ℕ} {D : Set (Space (n + 1))}
    {d : Space (n + 1) → ℝ} {θ' : Space n → ℝ}
    (lam : Space n → ℝ) (hlam : GloballySubanalyticOn univ lam)
    (hlampos : ∀ x, 0 < lam x) (s : ℚ)
    (c : Space n → ℝ) (hc : GloballySubanalyticOn univ c) (q : ℚ)
    (α β κ K : ℝ) (hκ : 0 < κ)
    (hbound : ∀ z ∈ D, |c (Fin.init z) * writingDist θ' z ^ (q : ℝ)| ≤ K)
    (hlow : ∀ z ∈ D, κ ≤ α + β * (c (Fin.init z) * writingDist θ' z ^ (q : ℝ)))
    (heq : ∀ z ∈ D, d z = lam (Fin.init z) * writingDist θ' z ^ (s : ℝ) *
      (α + β * (c (Fin.init z) * writingDist θ' z ^ (q : ℝ)))) :
    DefinableDistFactor D d θ' where
  lam := lam
  s := s
  M := 1
  c := fun _ => c
  q := fun _ => q
  E := fun v => α + β * v 0
  O := {v | κ / 2 < α + β * v 0}
  hlam := hlam
  hlampos := hlampos
  hc := fun _ => hc
  hO := isOpen_lt continuous_const
    (continuous_const.add (continuous_const.mul (continuous_apply 0)))
  hE := fun v _ => analyticAt_const.add (analyticAt_const.mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).analyticAt v))
  hEpos := fun v hv => lt_trans (half_pos hκ) hv
  hbdd := isBounded_of_coord_le K (by
    rintro _ ⟨z, hz, rfl⟩ j
    fin_cases j
    exact hbound z hz)
  hclosure := by
    have hcl : IsClosed {v : Space 1 | κ ≤ α + β * v 0} :=
      isClosed_le continuous_const
        (continuous_const.add (continuous_const.mul (continuous_apply 0)))
    refine (closure_minimal ?_ hcl).trans (fun v hv => lt_of_lt_of_le (half_lt_self hκ) hv)
    rintro _ ⟨z, hz, rfl⟩
    exact hlow z hz
  heq := fun z hz => by
    rw [heq z hz]
    rfl

/-- Recenter a `DefinableReducedWriting` along a `DefinableDistFactor`. -/
def DefinableReducedWriting.recenter {n : ℕ} {D : Set (Space (n + 1))}
    {f : Space (n + 1) → ℝ} (W : DefinableReducedWriting D f)
    {θ' : Space n → ℝ} (hθ' : GloballySubanalyticOn univ θ')
    (F : DefinableDistFactor D (writingDist W.θ) θ')
    (hne : ∀ z ∈ D, z (Fin.last n) ≠ θ' (Fin.init z)) :
    DefinableReducedWriting D f :=
  let Φ : Space (F.M + W.M) → Space W.M :=
    fun v j => rightBlock v j * F.E (leftBlock v) ^ (W.q j : ℝ)
  have hlbA : ∀ v, AnalyticAt ℝ (leftBlock : Space (F.M + W.M) → Space F.M) v :=
    fun v => (leftBlockCLM F.M W.M).analyticAt v
  have hrbA : ∀ v j, AnalyticAt ℝ (fun v : Space (F.M + W.M) => rightBlock v j) v :=
    fun v j => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (F.M + W.M) => ℝ)
      (Fin.natAdd F.M j)).analyticAt v
  have hEl : ∀ v, leftBlock v ∈ F.O →
      AnalyticAt ℝ (fun v : Space (F.M + W.M) => F.E (leftBlock v)) v :=
    fun v hv => (F.hE _ hv).comp (hlbA v)
  have hΦA : ∀ v, leftBlock v ∈ F.O → AnalyticAt ℝ Φ v := by
    intro v hv
    refine AnalyticAt.pi (fun j => (hrbA v j).mul ?_)
    exact analyticAt_rpow_const_of_pos (hEl v hv) (F.hEpos _ hv) _
  have hΦC : ContinuousOn Φ (leftBlock ⁻¹' F.O) :=
    fun v hv => (hΦA v hv).continuousAt.continuousWithinAt
  have hlbC : Continuous (leftBlock : Space (F.M + W.M) → Space F.M) :=
    (leftBlockCLM F.M W.M).continuous
  have hargs : ∀ z ∈ D, Φ (writingMonoArgs θ'
      (Fin.append F.c (fun j x => W.c j x * F.lam x ^ (W.q j : ℝ)))
      (Fin.append F.q (fun j => W.q j * F.s)) z) =
      writingMonoArgs W.θ W.c W.q z := by
    intro z hz
    funext j
    rw [writingMonoArgs_append]
    simp only [Φ, leftBlock_append, rightBlock_append, writingMonoArgs]
    rw [F.heq z hz]
    have hl := (F.hlampos (Fin.init z)).le
    have hd := writingDist_nonneg θ' z
    have he := (F.hEpos _ (F.hclosure (subset_closure (mem_image_of_mem _ hz)))).le
    rw [Real.mul_rpow (mul_nonneg hl (Real.rpow_nonneg hd _)) he,
      Real.mul_rpow hl (Real.rpow_nonneg hd _), ← Real.rpow_mul hd, Rat.cast_mul]
    ring_nf
  { θ := θ'
    A := fun x => W.A x * F.lam x ^ (W.r : ℝ)
    r := W.r * F.s
    M := F.M + W.M
    c := Fin.append F.c (fun j x => W.c j x * F.lam x ^ (W.q j : ℝ))
    q := Fin.append F.q (fun j => W.q j * F.s)
    V := fun v => F.E (leftBlock v) ^ (W.r : ℝ) * W.V (Φ v)
    O := leftBlock ⁻¹' F.O ∩ Φ ⁻¹' W.O
    hθ := hθ'
    hA := W.hA.mul (F.hlam.rpow_rat_of_pos GloballySubanalytic.univ
      (fun x _ => F.hlampos x) W.r) GloballySubanalytic.univ
    hc := fun j => Fin.addCases (fun i => by simpa using F.hc i)
      (fun i => by
        simpa using (W.hc i).mul (F.hlam.rpow_rat_of_pos GloballySubanalytic.univ
          (fun x _ => F.hlampos x) (W.q i)) GloballySubanalytic.univ) j
    hO := hΦC.isOpen_inter_preimage (F.hO.preimage hlbC) W.hO
    hV := fun v hv => (analyticAt_rpow_const_of_pos (hEl v hv.1) (F.hEpos _ hv.1) _).mul
      ((W.hV _ hv.2).comp (hΦA v hv.1))
    hVpos := fun v hv => mul_pos (Real.rpow_pos_of_pos (F.hEpos _ hv.1) _)
      (W.hVpos _ hv.2)
    hbdd := by
      obtain ⟨K₁, hK₁⟩ := exists_coord_bound F.hbdd
      obtain ⟨K₂, hK₂⟩ := exists_coord_bound W.hbdd
      have hcpt : IsCompact (closure (writingMonoArgs θ' F.c F.q '' D)) :=
        Metric.isCompact_of_isClosed_isBounded isClosed_closure F.hbdd.closure
      have hbound (j : Fin W.M) : ∃ K, ∀ w ∈ closure (writingMonoArgs θ' F.c F.q '' D),
          ‖F.E w ^ (-(W.q j : ℝ))‖ ≤ K := by
        refine hcpt.exists_bound_of_continuousOn (fun w hw => ?_)
        exact (analyticAt_rpow_const_of_pos (F.hE _ (F.hclosure hw))
          (F.hEpos _ (F.hclosure hw)) _).continuousAt.continuousWithinAt
      choose K₃ hK₃ using hbound
      refine isBounded_of_coord_le (max K₁ (K₂ * ∑ j, |K₃ j|)) ?_
      rintro _ ⟨z, hz, rfl⟩ j
      rw [writingMonoArgs_append]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Fin.append_left]
        exact le_trans (hK₁ _ (mem_image_of_mem _ hz) i) (le_max_left _ _)
      · simp only [Fin.append_right]
        have hw : writingMonoArgs θ' F.c F.q z ∈ closure (writingMonoArgs θ' F.c F.q '' D) :=
          subset_closure (mem_image_of_mem _ hz)
        have hepos := F.hEpos _ (F.hclosure hw)
        have hid : writingMonoArgs θ' (fun j x => W.c j x * F.lam x ^ (W.q j : ℝ))
            (fun j => W.q j * F.s) z i =
            writingMonoArgs W.θ W.c W.q z i *
              F.E (writingMonoArgs θ' F.c F.q z) ^ (-(W.q i : ℝ)) := by
          have := congrFun (hargs z hz) i
          rw [writingMonoArgs_append] at this
          simp only [Φ, leftBlock_append, rightBlock_append] at this
          rw [← this, mul_assoc, ← Real.rpow_add hepos, add_neg_cancel,
            Real.rpow_zero, mul_one]
        rw [hid, abs_mul]
        have h1 := hK₂ _ (mem_image_of_mem _ hz) i
        have h2 : |F.E (writingMonoArgs θ' F.c F.q z) ^ (-(W.q i : ℝ))| ≤ ∑ j, |K₃ j| := by
          have := hK₃ i _ hw
          rw [Real.norm_eq_abs] at this
          exact le_trans this (le_trans (le_abs_self _)
            (Finset.single_le_sum (f := fun j => |K₃ j|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ i)))
        have hK₂nn : 0 ≤ K₂ := le_trans (abs_nonneg _) h1
        calc |writingMonoArgs W.θ W.c W.q z i| *
              |F.E (writingMonoArgs θ' F.c F.q z) ^ (-(W.q i : ℝ))|
            ≤ K₂ * ∑ j, |K₃ j| := mul_le_mul h1 h2 (abs_nonneg _) hK₂nn
          _ ≤ max K₁ (K₂ * ∑ j, |K₃ j|) := le_max_right _ _
    hclosure := by
      intro v hv
      have hlbv : leftBlock v ∈ closure (writingMonoArgs θ' F.c F.q '' D) := by
        refine map_mem_closure hlbC hv ?_
        rintro _ ⟨z, hz, rfl⟩
        rw [writingMonoArgs_append, leftBlock_append]
        exact mem_image_of_mem _ hz
      refine ⟨F.hclosure hlbv, ?_⟩
      apply W.hclosure
      have hcont : ContinuousAt Φ v := (hΦA v (F.hclosure hlbv)).continuousAt
      have hmem := hcont.continuousWithinAt.mem_closure_image hv
      refine closure_mono ?_ hmem
      rintro _ ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      rw [hargs z hz]
      exact mem_image_of_mem _ hz
    hcenter := Or.inl hne
    heq := by
      intro z hz
      have hW := W.heq z hz
      rw [hW, ← hargs z hz, F.heq z hz]
      have hl := (F.hlampos (Fin.init z)).le
      have hd := writingDist_nonneg θ' z
      have he := (F.hEpos _ (F.hclosure (subset_closure (mem_image_of_mem _ hz)))).le
      generalize W.V (Φ _) = t
      rw [writingMonoArgs_append, leftBlock_append]
      rw [Real.mul_rpow (mul_nonneg hl (Real.rpow_nonneg hd _)) he,
        Real.mul_rpow hl (Real.rpow_nonneg hd _), ← Real.rpow_mul hd, Rat.cast_mul,
        mul_comm (F.s : ℝ) (W.r : ℝ)]
      ring }

@[simp] theorem DefinableReducedWriting.collapse_θ {n : ℕ}
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : DefinableReducedWriting C f) {φ : Space n → ℝ}
    (hφ : GloballySubanalyticOn univ φ)
    (hgraph : ∀ z ∈ C, z (Fin.last n) = φ (Fin.init z))
    {θ' : Space n → ℝ} (hθ' : GloballySubanalyticOn univ θ') :
    (W.collapse hφ hgraph hθ').θ = θ' := rfl

@[simp] theorem DefinableReducedWriting.recenter_θ {n : ℕ}
    {D : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : DefinableReducedWriting D f) {θ' : Space n → ℝ}
    (hθ' : GloballySubanalyticOn univ θ')
    (F : DefinableDistFactor D (writingDist W.θ) θ')
    (hne : ∀ z ∈ D, z (Fin.last n) ≠ θ' (Fin.init z)) :
    (W.recenter hθ' F hne).θ = θ' := rfl

/-! ### Step 4: Upgrading `CubeReducedWriting` to a finite `PreparedFamily` cover -/

/-- Any `CubeReducedWriting` on a globally subanalytic set `C` refines to a
finite globally subanalytic cover of `C` by `PreparedFamily`s via
`analyticCellRefinement_of_compatibleAnalyticCellDecomposition`. -/
theorem CubeReducedWriting.exists_prepared_cover {n : ℕ}
    {C : Set (Space (n + 1))} {f : Space (n + 1) → ℝ}
    (W : CubeReducedWriting C f) (hC : GloballySubanalytic C)
    (hsets : CompatibleAnalyticCellDecomposition) :
    ∃ (J : ℕ) (A : Fin J → Set (Space (n + 1))),
      (∀ k, GloballySubanalytic (A k)) ∧
      (∀ z ∈ C, ∃ k, z ∈ A k) ∧
      ∀ k, Nonempty (PreparedFamily (A k) (fun (_ : Fin 1) => f)) := by
  classical
  let F : Fin (W.M + 1 + 1) → Space n → ℝ :=
    Fin.cons W.θ (Fin.cons W.A W.c)
  have hF (j : Fin (W.M + 1 + 1)) : GloballySubanalyticOn univ (F j) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact W.hθ
    · refine Fin.cases ?_ (fun m => ?_) i
      · exact W.hA
      · exact W.hc m
  obtain ⟨D, _hDsets, hDfun⟩ :=
    analyticCellRefinement_of_compatibleAnalyticCellDecomposition hsets
      n 0 (W.M + 1 + 1) Fin.elim0 F (fun i => Fin.elim0 i) hF
  let A : Fin D.count → Set (Space (n + 1)) :=
    fun k => {z ∈ C | Fin.init z ∈ D.cell k}
  have hAdef (k : Fin D.count) : GloballySubanalytic (A k) :=
    hC.inter ((D.definableCell k).coordinatePreimage Fin.castSucc)
  refine ⟨D.count, A, hAdef, ?_, ?_⟩
  · intro z hz
    obtain ⟨k, hzk⟩ := (D.cover (Fin.init z)).mp (mem_univ _)
    exact ⟨k, hz, hzk⟩
  · intro k
    have hbase : GloballySubanalytic (parameterBase (A k)) :=
      GloballySubanalytic.projection (hAdef k)
    have hbaseSub : parameterBase (A k) ⊆ D.cell k := by
      rintro p ⟨t, ht⟩
      have hinit : Fin.init (Fin.snoc p t : Space (n + 1)) ∈ D.cell k := ht.2
      simpa only [Fin.init_snoc] using hinit
    have hθ_an : AnalyticOn ℝ W.θ (parameterBase (A k)) :=
      (hDfun k 0).1.mono hbaseSub
    have hA_an : AnalyticOn ℝ W.A (parameterBase (A k)) :=
      (hDfun k (Fin.succ 0)).1.mono hbaseSub
    have hA_sign : HasConstantSign W.A (D.cell k) :=
      (hDfun k (Fin.succ 0)).2
    have hA_zero : (∀ p ∈ parameterBase (A k), W.A p = 0) ∨
        (∀ p ∈ parameterBase (A k), W.A p ≠ 0) := by
      rcases hA_sign with hneg | hzero | hpos
      · exact Or.inr (fun p hp => (hneg p (hbaseSub hp)).ne)
      · exact Or.inl (fun p hp => hzero p (hbaseSub hp))
      · exact Or.inr (fun p hp => (hpos p (hbaseSub hp)).ne')
    have hc_an (j : Fin W.M) : AnalyticOn ℝ (W.c j) (parameterBase (A k)) :=
      (hDfun k (Fin.succ (Fin.succ j))).1.mono hbaseSub
    exact ⟨{
      center := W.θ
      centerDefinable := W.hθ.mono hbase (subset_univ _)
      centerAnalytic := hθ_an
      side := W.s
      sideSign := W.hs
      centerSign := fun z hz => W.hsign z hz.1
      centerClose := by
        rcases W.hclose with h0 | ⟨ε, hε0, hε1, hcl⟩
        · exact Or.inl (fun p ⟨t, ht⟩ => h0 p ⟨t, ht.1⟩)
        · exact Or.inr ⟨ε, hε0, hε1, fun z hz => hcl z hz.1⟩
      coefficient := fun _ => W.A
      coefficientDefinable := fun _ => W.hA.mono hbase (subset_univ _)
      coefficientAnalytic := fun _ => hA_an
      coefficientZero := fun _ => hA_zero
      exponent := fun _ => W.r
      argumentCount := W.M
      argumentCoefficient := W.c
      argumentDefinable := fun j => (W.hc j).mono hbase (subset_univ _)
      argumentAnalytic := hc_an
      argumentExponent := W.q
      unit := fun _ => W.V
      unitNeighborhood := ⟨W.O, W.hO, W.hcube, fun _ => ⟨W.hV, W.hVpos⟩⟩
      boundedArguments := fun z hz => W.hbdd z hz.1
      representation := fun _ z hz => W.heq z hz.1 }⟩

end Hilbert16.Preparation
