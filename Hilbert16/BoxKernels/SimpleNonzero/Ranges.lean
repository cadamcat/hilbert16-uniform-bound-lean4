import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData
import Hilbert16.Blueprint.Elimination.OneRateNormalization.StableRoomData
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Cases.ScalarSubarc
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceCatalog
import Hilbert16.Blueprint.Terminal.Cases.TerminalPieceSplit
import Hilbert16.BoxKernels.AdditiveKernel.Room
import Hilbert16.BoxKernels.PowerNozero.BoxPath
import Hilbert16.BoxKernels.PowerNozero.Catalog
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Cover
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Family
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Pending.ActionLower
import Hilbert16.BoxKernels.SimpleNonzero.Additive.Spec
import Hilbert16.BoxKernels.SimpleNonzero.AdditiveRoom
import Hilbert16.BoxKernels.SimpleNonzero.Cut
import Hilbert16.BoxKernels.SimpleNonzero.Form
import Hilbert16.BoxKernels.SimpleNonzero.FormExists
import Hilbert16.BoxKernels.SimpleNonzero.Levels
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Cover
import Hilbert16.BoxKernels.SimpleNonzero.Ordinary.Family
import Hilbert16.BoxKernels.SimpleNonzero.Pending.LevelsPunct
import Hilbert16.BoxKernels.SimpleNonzero.Split
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Cover
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Family
import Hilbert16.BoxKernels.SimpleNonzero.Stable.Spec
import Hilbert16.BoxKernels.SimpleZero.Covers
import Hilbert16.BoxKernels.SimpleZero.Form
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.Challenge
import Hilbert16.Preparation.Statements
import Hilbert16.TerminalAnnuli.ChartDynamics
/-!
# Cutting a box with nonzero time exponent at the levels of `B τ^λ`

The levels `c, 2c, …, Kc` of the cut quantity `u = B τ^λ` cut a box into
pieces on which `u` stays in an interval of length `c`, and the piece
`u > K c`. Along an actual subarc of a bounded piece the power clock `u`
moves by less than `c`; for `c` small against the factor room this is the
power-clock passage of the nozero boxes (short letters for bounded clock
ratio, trimmed one-rate letters with the layer `u` otherwise). Above a large
level the root branches carry the additive action form: additive letters
(model (A)) for a large action ratio, stable one-rate or ordinary letters in
the normalized clock for a bounded ratio.
Source: 10-terminal.tex:143–194, 266–359.
-/

noncomputable section

namespace Hilbert16.BoxKernels

open Hilbert16.Blueprint Hilbert16.TerminalAnnuli Set

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A} {ε : ℝ}
variable {N : TerminalBoxForm P ε}

/-- A common upper bound of finitely many numbers above a given one. -/
theorem exists_gt_ge_fin {n : ℕ} (q : Fin n → ℝ) (c : ℝ) :
    ∃ q₀, c < q₀ ∧ ∀ i, q i ≤ q₀ := by
  refine ⟨|c| + ∑ i, |q i| + 1, ?_, fun i => ?_⟩
  · have : 0 ≤ ∑ i, |q i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    linarith [le_abs_self c]
  · have := Finset.single_le_sum (f := fun j => |q j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
    linarith [le_abs_self (q i), abs_nonneg c]

/-- Above a large level of `B τ^λ`, a large action ratio `Q > 4 q`: the
additive equation is exactly model (A) in its damped direction, with `γ / w`
as a negative profile; damped additive letters from explicit rooms below the
library room `κ`, for a form whose size is small against that room. The
inner action is a fixed multiple of `B τ^λ` at least, hence above every
threshold of the finitely many rooms.
Source: 10-terminal.tex:303–330. -/
theorem simple_nonzero_additive_cover (κ : Elimination.AdditiveARoomData → ℝ)
    (hκ : ∀ D, 0 < κ D)
    (hlib : AdditiveExplicitLibrary κ)
    (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (hsize : ∀ σ : ℝ, (σ = -1 ∨ σ = 1) →
      2 * Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)) ≤ addAmpOf κ Fm hlam σ) :
    ∃ q₀ : ℝ, ∀ q, q₀ ≤ q → SubarcCover P (fun V curve start finish =>
      Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp ∧
      (∀ t ∈ Icc start finish,
        boxCutValue N (Fin.append (A.parameter V) (planeCoordinates (curve t))) ∈ Ioi q) ∧
      4 * Fm.actionLo V curve start finish < Fm.outerAction V curve start finish) := by
  obtain ⟨F1, hF1⟩ := exists_addFamily κ hκ hlib Fm hlam (-1) (Or.inl rfl)
  obtain ⟨F2, hF2⟩ := exists_addFamily κ hκ hlib Fm hlam 1 (Or.inr rfl)
  obtain ⟨c, hc, hlow⟩ := Fm.exists_action_lower
  obtain ⟨T1, -, hT1⟩ := exists_gt_ge_fin (fun q => (F1.M q).thr) 0
  obtain ⟨T2, -, hT2⟩ := exists_gt_ge_fin (fun q => (F2.M q).thr) 0
  set T := max T1 T2 + 1 with hT
  have hT1' : ∀ q, (F1.M q).thr < T := fun q => by
    have := hT1 q; have := le_max_left T1 T2; linarith
  have hT2' : ∀ q, (F2.M q).thr < T := fun q => by
    have := hT2 q; have := le_max_right T1 T2; linarith
  refine ⟨T / c, fun q hq => ?_⟩
  have c1 := add_cover_of_family Fm hlam L0 (Or.inl rfl) F1
    (fun r => by rw [hF1 r]; exact hsize (-1) (Or.inl rfl)) hT1'
  have c2 := add_cover_of_family Fm hlam L0 (Or.inr rfl) F2
    (fun r => by rw [hF2 r]; exact hsize 1 (Or.inr rfl)) hT2'
  refine (c1.union c2).mono ?_
  intro V curve start finish h ⟨hs, hu, h4⟩
  have hst : start ∈ Icc start finish := left_mem_Icc.mpr h.ordered.le
  have hfi : finish ∈ Icc start finish := right_mem_Icc.mpr h.ordered.le
  have hsup := Fm.supp_path V h.degree curve start finish (fun s _ => h.solution s) h.admissible hs
  have hTle : ∀ t ∈ Icc start finish, T ≤ Fm.actionAt V curve t := by
    intro t ht
    have h1 := hlow V curve t (hsup t ht)
    have h2 : q < boxCutValue N (Fin.append (A.parameter V) (planeCoordinates (curve t))) := hu t ht
    have h3 : T / c * c = T := div_mul_cancel₀ T hc.ne'
    nlinarith
  have hlo : T ≤ Fm.actionLo V curve start finish := le_min (hTle start hst) (hTle finish hfi)
  obtain ⟨K, -, hKdom, hK⟩ := Fm.phys_dom
  have hw := hKdom (hK _ hs)
  rw [append_castAdd_param] at hw
  have hb0 := Fm.base_ne _ hw
  rcases lt_or_gt_of_ne hb0 with hneg | hpos
  · have hn : Fm.base (boxArg N (A.parameter V) (chartAlong P V curve start)) < 0 := hneg
    exact Or.inl ⟨hs, by linarith, hlo, h4⟩
  · have hp : 0 < Fm.base (boxArg N (A.parameter V) (chartAlong P V curve start)) := hpos
    exact Or.inr ⟨hs, by linarith, hlo, h4⟩

/-- Above a large level of `B τ^λ`, a bounded action ratio `Q ≤ 4 q` and a
large additive length `S = Q - q`: in the normalized clock `s = (A - q) / S`
the equation `v_s = σ S v + M (y + δ)⁻¹ ĝ(Y, v)` is a stable one-rate model
after orienting `s`; stable letters. Source: 10-terminal.tex:331–349. -/
theorem simple_nonzero_stable_cover (κs : Elimination.StableRoomData → ℝ)
    (hκs : ∀ D, 0 < κs D) (hlibs : StableExplicitLibrary κs)
    (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (hsizeS : 2 * Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) ≤ stAmpOf κs Fm) :
    ∃ S₀ q₀ : ℝ, ∀ q, q₀ ≤ q → SubarcCover P (fun V curve start finish =>
      Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp ∧
      (∀ t ∈ Icc start finish,
        boxCutValue N (Fin.append (A.parameter V) (planeCoordinates (curve t))) ∈ Ioi q) ∧
      Fm.outerAction V curve start finish ≤ 4 * Fm.actionLo V curve start finish ∧
      S₀ ≤ Fm.outerAction V curve start finish - Fm.actionLo V curve start finish) := by
  obtain ⟨F1⟩ := exists_stFamily κs hκs hlibs Fm hlam false
  obtain ⟨F2⟩ := exists_stFamily κs hκs hlibs Fm hlam true
  obtain ⟨T1, -, hT1⟩ := exists_gt_ge_fin (fun q => (F1.M q).thr) 0
  obtain ⟨T2, -, hT2⟩ := exists_gt_ge_fin (fun q => (F2.M q).thr) 0
  set T := max T1 T2 + 1 with hT
  have hT1' : ∀ q, (F1.M q).thr < T := fun q => by
    have := hT1 q; have := le_max_left T1 T2; linarith
  have hT2' : ∀ q, (F2.M q).thr < T := fun q => by
    have := hT2 q; have := le_max_right T1 T2; linarith
  refine ⟨T, 0, fun q _ => ?_⟩
  have c1 := st_cover_of_family Fm hlam L0 (σ := -1) (Or.inl rfl) (rev := false)
    (Or.inl ⟨rfl, rfl⟩) F1 hsizeS hT1'
  have c2 := st_cover_of_family Fm hlam L0 (σ := 1) (Or.inr rfl) (rev := true)
    (Or.inr ⟨rfl, rfl⟩) F2 hsizeS hT2'
  refine (c1.union c2).mono ?_
  intro V curve start finish _ ⟨hs, _, h4, hS⟩
  obtain ⟨K, -, hKdom, hK⟩ := Fm.phys_dom
  have hw := hKdom (hK _ hs)
  rw [append_castAdd_param] at hw
  have hb0 := Fm.base_ne _ hw
  rcases lt_or_gt_of_ne hb0 with hneg | hpos
  · have hn : Fm.base (boxArg N (A.parameter V) (chartAlong P V curve start)) < 0 := hneg
    exact Or.inl ⟨hs, by linarith, hS, h4⟩
  · have hp : 0 < Fm.base (boxArg N (A.parameter V) (chartAlong P V curve start)) := hpos
    exact Or.inr ⟨hs, by linarith, hS, h4⟩

/-- Above a large level of `B τ^λ`, a bounded action ratio and a bounded
additive length `S < S₀`: the normalized equation has a bounded field on the
unit interval; ordinary letters. Source: 10-terminal.tex:331–349. -/
theorem simple_nonzero_short_action_cover (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P) (hsizeO : OrdSize Fm hlam) (S₀ : ℝ) :
    ∃ q₀ : ℝ, ∀ q, q₀ ≤ q → SubarcCover P (fun V curve start finish =>
      Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp ∧
      (∀ t ∈ Icc start finish,
        boxCutValue N (Fin.append (A.parameter V) (planeCoordinates (curve t))) ∈ Ioi q) ∧
      Fm.outerAction V curve start finish ≤ 4 * Fm.actionLo V curve start finish ∧
      Fm.outerAction V curve start finish - Fm.actionLo V curve start finish < S₀) := by
  obtain ⟨F1⟩ := exists_ordFamily Fm hlam hsizeO false S₀
  obtain ⟨F2⟩ := exists_ordFamily Fm hlam hsizeO true S₀
  refine ⟨0, fun q _ => ?_⟩
  have c1 := ord_cover_of_family Fm hlam L0 (σ := -1) (Or.inl rfl) (rev := false)
    (Or.inl ⟨rfl, rfl⟩) F1 hsizeO
  have c2 := ord_cover_of_family Fm hlam L0 (σ := 1) (Or.inr rfl) (rev := true)
    (Or.inr ⟨rfl, rfl⟩) F2 hsizeO
  refine (c1.union c2).mono ?_
  intro V curve start finish _ ⟨hs, _, h4, hS⟩
  obtain ⟨K, -, hKdom, hK⟩ := Fm.phys_dom
  have hw := hKdom (hK _ hs)
  rw [append_castAdd_param] at hw
  have hb0 := Fm.base_ne _ hw
  rcases lt_or_gt_of_ne hb0 with hneg | hpos
  · have hn : Fm.base (boxArg N (A.parameter V) (chartAlong P V curve start)) < 0 := hneg
    exact Or.inl ⟨hs, by linarith, hS, h4⟩
  · have hp : 0 < Fm.base (boxArg N (A.parameter V) (chartAlong P V curve start)) := hpos
    exact Or.inr ⟨hs, by linarith, hS, h4⟩

/-- Above a large level of `B τ^λ`: additive letters for a large action ratio,
stable or ordinary letters in the normalized clock for a bounded ratio.
Source: 10-terminal.tex:316–349. -/
theorem simple_nonzero_high_cover (κ : Elimination.AdditiveARoomData → ℝ)
    (hκ : ∀ D, 0 < κ D) (hlib : AdditiveExplicitLibrary κ)
    (κs : Elimination.StableRoomData → ℝ) (hκs : ∀ D, 0 < κs D) (hlibs : StableExplicitLibrary κs)
    (Fm : SimpleNonzeroForm N) (hlam : N.clockPower ≠ 0)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (hsize : ∀ σ : ℝ, (σ = -1 ∨ σ = 1) →
      2 * Fm.size * Real.exp (addExpSum (nonzeroSlow N hlam)) ≤ addAmpOf κ Fm hlam σ)
    (hsizeS : 2 * Fm.size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) ≤ stAmpOf κs Fm)
    (hsizeO : OrdSize Fm hlam) :
    ∃ q : ℝ, SubarcCover P (fun V curve start finish =>
      Fin.append (A.parameter V) (planeCoordinates (curve start)) ∈ Fm.supp ∧
      ∀ t ∈ Icc start finish,
        boxCutValue N (Fin.append (A.parameter V) (planeCoordinates (curve t))) ∈ Ioi q) := by
  obtain ⟨qa, ha⟩ := simple_nonzero_additive_cover κ hκ hlib Fm hlam L0 hsize
  obtain ⟨S₀, qs, hs⟩ := simple_nonzero_stable_cover κs hκs hlibs Fm hlam L0 hsizeS
  obtain ⟨qo, ho⟩ := simple_nonzero_short_action_cover Fm hlam L0 hsizeO S₀
  set q := max qa (max qs qo) with hq
  refine ⟨q, ((ha q (le_max_left _ _)).union ((hs q ((le_max_left _ _).trans (le_max_right _ _))).union
    (ho q ((le_max_right _ _).trans (le_max_right _ _))))).mono ?_⟩
  intro V curve start finish _ ⟨hst, hu⟩
  by_cases h4 : 4 * Fm.actionLo V curve start finish < Fm.outerAction V curve start finish
  · exact Or.inl ⟨hst, hu, h4⟩
  · push_neg at h4
    by_cases hS : S₀ ≤ Fm.outerAction V curve start finish - Fm.actionLo V curve start finish
    · exact Or.inr (Or.inl ⟨hst, hu, h4, hS⟩)
    · exact Or.inr (Or.inr ⟨hst, hu, h4, not_le.mp hS⟩)

/-- The power clock of the cut box along a curve is the cut quantity. -/
theorem powerClockAlong_cut {S : Set (Space (a + 2))}
    {hfib : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈ P.region ∩ S}}
    {hdef : Preparation.GloballySubanalytic (P.region ∩ S)}
    (V : PolynomialVectorField) (curve : ℝ → Plane) (t : ℝ) :
    powerClockAlong (PieceCut.boxCut (hfib := hfib) (hdef := hdef) N) V curve t =
      boxCutValue N (Fin.append (A.parameter V) (planeCoordinates (curve t))) := by
  unfold powerClockAlong boxCutValue
  rw [append_castAdd_param]
  rfl

/-- A piece of a box with nonzero time exponent on which `B τ^λ` stays in an
interval of length `c`, small against the factor room, has a catalog: the
power-clock passages of the nozero boxes. Source: 10-terminal.tex:179–194, 350–359. -/
theorem bounded_cut_catalog (hε : 0 < ε) (hlam : N.clockPower ≠ 0)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (hερ : ε ≤ N.factor.radius / 2) {c : ℝ} (hc : 0 < c)
    (hsmall : 3 / 2 * c * N.factor.field.bound / |(N.clockPower : ℝ)| < N.factor.radius / 2)
    {T : Set ℝ} {b : ℝ} (hTb : T ⊆ Ioo b (b + c))
    (hfib : ∀ p, IsOpen {z : Plane | Fin.append p (planeCoordinates z) ∈
      P.region ∩ {x | boxCutValue N x ∈ T}})
    (hdef : Preparation.GloballySubanalytic (P.region ∩ {x | boxCutValue N x ∈ T})) :
    Nonempty (TerminalPieceCatalog (pieceCut P {x | boxCutValue N x ∈ T} hfib hdef)) := by
  refine power_increment_catalog_core (PieceCut.boxCut N) (PieceCut.literalCut L0) hε hlam c hc
    hsmall hερ ?_
  intro V curve start finish h t₁ h₁ t₂ h₂
  rw [powerClockAlong_cut, powerClockAlong_cut]
  have e₁ := hTb (h.admissible t₁ h₁).2
  have e₂ := hTb (h.admissible t₂ h₂).2
  rw [abs_le]
  constructor <;> linarith [e₁.1, e₁.2, e₂.1, e₂.2]
  
/-- Finitely many root branches covering a box with nonzero time exponent
and definable amplitude give a split of the box at equally spaced levels of
`B τ^λ`. Source: 10-terminal.tex:9–19, 179–194, 266–359, 1135–1145. -/
theorem simple_nonzero_split_of_forms (κ : Elimination.AdditiveARoomData → ℝ)
    (hκ : ∀ D, 0 < κ D) (hlib : AdditiveExplicitLibrary κ)
    (κs : Elimination.StableRoomData → ℝ) (hκs : ∀ D, 0 < κs D) (hlibs : StableExplicitLibrary κs)
    (hε : 0 < ε) {n : ℕ} (Fm : Fin n → SimpleNonzeroForm N)
    (hcov : ∀ x ∈ P.region, ∃ i, x ∈ (Fm i).supp) (hlam : N.clockPower ≠ 0)
    (hsize : ∀ i, ∀ σ : ℝ, (σ = -1 ∨ σ = 1) →
      2 * (Fm i).size * Real.exp (addExpSum (nonzeroSlow N hlam)) ≤ addAmpOf κ (Fm i) hlam σ)
    (hsizeS : ∀ i, 2 * (Fm i).size * Real.exp (2 * addExpSum (nonzeroSlow N hlam)) ≤
      stAmpOf κs (Fm i))
    (hsizeO : ∀ i, OrdSize (Fm i) hlam)
    (L0 : Hilbert16.Blueprint.LiteralChartPresentation P)
    (hερ : ε ≤ N.factor.radius / 2)
    (hB : Preparation.GloballySubanalyticOn P.region
      (fun x => N.amplitude (fun j => x (Fin.castAdd 2 j)))) :
    Nonempty (TerminalPieceSplit P ε) := by
  have hl : 0 < |(N.clockPower : ℝ)| := abs_pos.mpr (by exact_mod_cast hlam)
  have hρ := N.factor.radius_positive
  have hM := N.factor.field.bound_positive
  set c := |(N.clockPower : ℝ)| * N.factor.radius / (4 * N.factor.field.bound) with hcdef
  have hc : 0 < c := by positivity
  have hsmall : 3 / 2 * c * N.factor.field.bound / |(N.clockPower : ℝ)| < N.factor.radius / 2 := by
    have e : 3 / 2 * c * N.factor.field.bound / |(N.clockPower : ℝ)| = 3 / 8 * N.factor.radius := by
      rw [hcdef]; field_simp; ring
    rw [e]; linarith
  choose qs hhigh using fun i =>
    simple_nonzero_high_cover κ hκ hlib κs hκs hlibs (Fm i) hlam L0 (hsize i) (hsizeS i)
      (hsizeO i)
  obtain ⟨q, -, hqge⟩ := exists_gt_ge_fin qs 0
  set K : ℕ := ⌈q / c⌉₊ with hK
  have hKq : q ≤ K * c := by
    have := Nat.le_ceil (q / c)
    rwa [div_le_iff₀ hc] at this
  have hu := boxCutValue_definable N hB
  have hdef : ∀ l, Preparation.GloballySubanalytic
      (P.region ∩ {x | boxCutValue N x ∈ levelSets c K l}) := by
    intro l
    unfold levelSets
    split_ifs
    · exact boxCut_between_definable N hu _ _
    · exact boxCut_gt_definable N hu _
  refine box_cut_split_family N hlam (levelSets c K) (levelSets_isOpen c K) hdef
    (levelSets_punct hc K) fun l => ?_
  by_cases hlK : (l : ℕ) < K
  · have hT : levelSets c K l ⊆ Ioo ((l : ℕ) * c) ((l : ℕ) * c + c) := by
      intro y hy
      simp only [levelSets, hlK, if_true] at hy
      exact ⟨hy.1, by linarith [hy.2]⟩
    exact bounded_cut_catalog hε hlam L0 hερ hc hsmall hT _ _
  · have hT : levelSets c K l = Ioi (K * c) := by simp [levelSets, hlK]
    refine PieceCut.catalog_cut ?_
    refine (SubarcCover.iUnion_fin hhigh).mono fun V curve start finish h hr => ?_
    obtain ⟨i, hi⟩ := hcov _ (h.admissible start (left_mem_Icc.mpr h.ordered.le))
    refine ⟨i, hi, fun t ht => ?_⟩
    have := hr t ht
    simp only [mem_ofPred_eq, hT, mem_Ioi] at this
    exact lt_of_le_of_lt ((hqge i).trans hKq) this

end Hilbert16.BoxKernels
