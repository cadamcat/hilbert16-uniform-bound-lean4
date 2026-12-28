import Hilbert16.AdditiveA.Pending.PrefixSourcesWeighted.PathDefectChain
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CostLoss
import Hilbert16.CleanRoom.Calculus.RateFamily
import Hilbert16.CleanRoom.Calculus.ScaleDisplacement
import Hilbert16.CleanRoom.Calculus.ScaleLoss
import Hilbert16.OneRateLayers.Stable.Dispersal.Pending.WeightedDefect.PathIdentity
import Hilbert16.PacketCalculus.TriangularAnalytic
import Hilbert16.RequestRooms.AngularRooms
/-! # Supported sources from the size of a defect

A core whose cutoffs contain one with a nonzero derivative at every point can charge a defect to every cutoff cost which its
band admits. So a defect below the sum of the exponentials of these costs is a finite sum of supported sources, one for each
admitted cutoff. The defect along the path is the sum of the independent defects with the conjugate derivatives of the
retained inputs; far out these derivatives are small against the same costs.
Source: `03-separation.tex:174–205`; `04-calculus.tex:20–31,101–127,356–402`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {R : PacketRequest m n k b} {ι : Type}

/-! ### The path -/

/-- Far out, the derivatives of the retained inputs are small against the costs of the cutoffs.
Source: `02-flags.tex:352–364`; `04-calculus.tex:46–57,110–127`. -/
theorem exists_input_loss (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) (order : m + 3 ≤ R.taylorOrder)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ L K, 0 ≤ K ∧ ∀ i sign (j r : Fin m) node z, Admissible F j r node → z ∈ ((A.test i).geometry.room sign j).domain →
      Far (A.test i).path L z.re → ∀ c : Fin (n + k), (∀ l, c = Fin.natAdd n l → j ≤ F.freeNode l) →
        ‖deriv (fun ζ => (A.test i).input ζ c) z‖ ≤
          Real.exp (δ * cutoffCost ((A.test i).geometry.determination sign j) r node z + K) := by
  obtain ⟨D, ordinary⟩ := RateFamily.exists_derivative_bound A
  have B0 := bound_pos A
  have hη : 0 < δ / bound A := div_pos hδ B0
  obtain ⟨L, refs⟩ := exists_reference_loss A rooms order hη
  refine ⟨L, max D 0 + bound A * 2, by positivity, fun i sign j r node z h hz far c retained => ?_⟩
  let T := A.test i
  let cost := cutoffCost (T.geometry.determination sign j) r node z
  have cost0 : 0 ≤ cost := cutoffCost_nonneg T.geometry hz r h.cosine
  have small : 0 ≤ δ * cost := mul_nonneg hδ.le cost0
  have base : 0 ≤ max D 0 := le_max_right _ _
  have analytic := Hilbert16.PacketCalculus.PacketTest.input_analyticAt T (T.room_ordinary_range hz).1 (T.geometry.path_domain sign j hz)
  revert retained
  refine Fin.addCases (fun q _ => ?_) (fun l retained => ?_) c
  · have part : (fun ζ => T.input ζ (Fin.castAdd k q)) = fun ζ => T.ordinary.value ζ q :=
      funext fun ζ => Fin.append_left _ _ _
    have value := (T.ordinary.holomorphic z (T.room_ordinary_range hz).1).differentiableAt.hasDerivAt
    change ‖deriv (fun ζ => T.input ζ (Fin.castAdd k q)) z‖ ≤ _
    rw [part, (hasDerivAt_pi.mp value q).deriv]
    refine (norm_le_pi_norm (deriv T.ordinary.value z) q).trans ((ordinary i sign j z hz).trans ?_)
    refine (le_max_left D 0).trans (((lt_add_one _).le.trans (Real.add_one_le_exp _)).trans (Real.exp_le_exp.mpr ?_))
    change max D 0 ≤ δ * cost + _
    linarith
  · have free := retained l rfl
    have part : (fun ζ => T.input ζ (Fin.natAdd n l)) = fun ζ => Complex.exp (T.path.freeLog ζ l) :=
      funext fun ζ => Fin.append_right _ _ _
    change ‖deriv (fun ζ => T.input ζ (Fin.natAdd n l)) z‖ ≤ _
    have one : 1 ≤ T.geometry.jetOrder := by
      have := T.geometry_order
      omega
    have jets := T.geometry.free_path_jets sign j l 1 z free one hz
    have point : (z.re : ℂ) + Complex.I * z.im = z := by rw [mul_comm Complex.I, Complex.re_add_im]
    have dz : HasDerivAt (fun ζ => T.input ζ (Fin.natAdd n l)) (deriv (fun ζ => T.input ζ (Fin.natAdd n l)) z) z :=
      ((analyticAt_pi_iff.mp analytic) (Fin.natAdd n l)).differentiableAt.hasDerivAt
    have line : HasDerivAt (fun u : ℝ => (u : ℂ) + Complex.I * z.im) 1 z.re :=
      (Complex.ofRealCLM.hasDerivAt (x := z.re)).add_const _
    have horizontal : realJet 1 (fun u : ℝ => Complex.exp (T.path.freeLog ((u : ℂ) + Complex.I * z.im) l)) z.re =
        deriv (fun ζ => T.input ζ (Fin.natAdd n l)) z := by
      have moved := HasDerivAt.comp_of_eq (h₂ := fun ζ => T.input ζ (Fin.natAdd n l)) z.re dz line point.symm
      rw [mul_one] at moved
      rw [← moved.deriv]
      simp only [realJet, Function.iterate_one]
      exact congrArg (fun f => deriv f z.re) (funext fun u => (congrFun part _).symm)
    rw [horizontal] at jets
    refine jets.trans (Real.exp_le_exp.mpr ?_)
    have ref := refs i sign j r node z h hz far (F.freeNode l) free
    have pos : 0 ≤ T.path.referenceLog (F.freeNode l) z.re :=
      (zero_lt_one.trans (T.geometry.reference_positive sign j _ _ hz.1)).le
    calc T.geometry.constant * T.path.referenceLog (F.freeNode l) z.re ≤ bound A * (δ / bound A * cost + 2) :=
          mul_le_mul (constant_le A i) ref pos B0.le
      _ = δ * cost + bound A * 2 := by field_simp
      _ ≤ _ := by
          change _ ≤ δ * cost + _
          linarith

/-- The defect along the path, at half of the precision of the independent defects.
Source: `04-calculus.tex:20–31,101–127`. -/
theorem exists_path_loss (A : ControlledPacketTests F b R ι) (rooms : A.InAngularRooms) (order : m + 3 ≤ R.taylorOrder)
    {p : ℝ} (hp : 0 < p) :
    ∃ L K, 0 < K ∧ ∀ i sign (j : Fin m) z, z ∈ ((A.test i).geometry.room sign j).domain → Far (A.test i).path L z.re →
      ∀ (g : LiftedFunction Tag (n + k)), g.IndependentBefore (fun l => (F.freeNode l).val) j.val →
        ∀ (D : Set ℂ) (V : LiftedEvaluation g D (A.test i).input), IsOpen D → z ∈ D →
          ∀ (w : List (ComplexDerivativeSlot (n + k))) (C : ℝ), 0 ≤ C →
            (∀ c, ‖liftedDefect V w (.independent c) z‖ ≤ C * defectSize ((A.test i).geometry.determination sign j) j p z) →
              ‖liftedDefect V w .path z‖ ≤ C * (K * defectSize ((A.test i).geometry.determination sign j) j (p / 2) z) := by
  obtain ⟨L, K, K0, inputs⟩ := exists_input_loss A rooms order (half_pos hp)
  refine ⟨L, (n + k + 1 : ℝ) * Real.exp K, by positivity, fun i sign j z hz far g independent D V openD zD w C C0 bounds => ?_⟩
  let T := A.test i
  let S := T.geometry.determination sign j
  have analytic := Hilbert16.PacketCalculus.PacketTest.input_analyticAt T (T.room_ordinary_range hz).1 (T.geometry.path_domain sign j hz)
  have half0 := defectSize_nonneg S j (p / 2) z
  have target0 : 0 ≤ C * (Real.exp K * defectSize S j (p / 2) z) := mul_nonneg C0 (mul_nonneg (Real.exp_pos _).le half0)
  rw [Hilbert16.AdditiveA.liftedDefect_path_eq_sum V openD zD analytic.differentiableAt w]
  have each (c : Fin (n + k)) : ‖liftedDefect V w (.independent c) z * (starRingEnd ℂ) (deriv (fun ζ => T.input ζ c) z)‖ ≤
      C * (Real.exp K * defectSize S j (p / 2) z) := by
    by_cases retained : ∀ l, c = Fin.natAdd n l → j ≤ F.freeNode l
    · rw [norm_mul, RCLike.norm_conj]
      refine (mul_le_mul_of_nonneg_right (bounds c) (norm_nonneg _)).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ C0
      unfold defectSize
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun x hx => ?_
      refine (mul_le_mul_of_nonneg_left (inputs i sign j x.1 x.2 z (mem_admissible.mp hx) hz far c retained) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    · push_neg at retained
      obtain ⟨l, rfl, earlier⟩ := retained
      obtain ⟨W, r, _, hzW, _, hloc⟩ := V.locally_represented z zD
      have zU : z ∈ W ∩ D := ⟨hzW, zD⟩
      have zero := Hilbert16.OneRateLayers.StableWeightedDefect.jet_free_defect_zero g (fun l => (F.freeNode l).val) j.val
        independent r w (T.input z) (hloc z zU).1 l (Fin.lt_def.mp earlier)
      have same : liftedDefect V w (.independent (Fin.natAdd n l)) z = 0 := by
        rw [← zero]
        change V.jet ((Fin.natAdd n l, true) :: w) z - Complex.I * V.jet ((Fin.natAdd n l, false) :: w) z = _
        rw [(hloc z zU).2 ((Fin.natAdd n l, true) :: w), (hloc z zU).2 ((Fin.natAdd n l, false) :: w)]
        rfl
      rw [same, zero_mul, norm_zero]
      exact target0
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ => each c).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  nlinarith [target0]

/-! ### Sources -/

section Sources

variable {K : PacketCore Tag F n b} {T : PacketTest F n b R} (E : PacketEvaluation K T) (sign : Bool) (j : Fin m) (H : RateThreshold m)

/-- A cutoff whose first derivatives have no common zero at any point. Source: `03-separation.tex:174–205`. -/
def Live (c : K.Cutoff) : Prop :=
  ∀ z, z ∈ E.cutoffDomain c ∧ ∃ slot : ComplexDerivativeSlot (n + k), (E.cutoff c).jet [slot] z ≠ 0

variable {E sign j} {c : K.Cutoff}

/-- The part of a defect at one admitted cutoff. Source: `03-separation.tex:174–205`; `04-calculus.tex:101–127`. -/
def cutoffSource (live : Live E c) {D : Set ℂ} {f : ℂ → ℂ} {C p : ℝ} (C0 : 0 < C) (p0 : 0 < p)
    (bound : ∀ z ∈ D, ‖f z‖ ≤ C * defectSize (T.geometry.determination sign j) j p z) (x : Fin m × Option (Fin m))
    (hx : Admissible F j x.1 x.2) : PacketSource E sign j H := by
  classical
  exact
  { mechanism := .cutoff c x.1 hx.earlier hx.dependent hx.children x.2 hx.cosine
    value := fun z => if z ∈ D then f z * (Real.exp (-p * cutoffCost (T.geometry.determination sign j) x.1 x.2 z) /
      defectSize (T.geometry.determination sign j) j p z : ℝ) else 0
    support := fun z _ => live z
    cost := fun z => cutoffCost (T.geometry.determination sign j) x.1 x.2 z + 1
    costLower := 1
    costLower_positive := one_pos
    cost_comparison := fun z _ _ _ => by
      rw [cutoff_baseline, one_mul]
      linarith
    cost_positive := fun z hz _ _ => by linarith [cutoffCost_nonneg T.geometry hz x.1 hx.cosine]
    prefactor := C * Real.exp p
    prefactor_positive := mul_pos C0 (Real.exp_pos p)
    precision := p
    precision_positive := p0
    estimate := fun z _ _ => by
      have right : 0 ≤ C * Real.exp p * Real.exp (-p * (cutoffCost (T.geometry.determination sign j) x.1 x.2 z + 1)) := by positivity
      by_cases hz : z ∈ D
      · rw [if_pos hz, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have pos : 0 < defectSize (T.geometry.determination sign j) j p z :=
          (Real.exp_pos _).trans_le (le_defectSize _ hx p z)
        rw [abs_of_nonneg (div_nonneg (Real.exp_pos _).le pos.le)]
        refine (mul_le_mul_of_nonneg_right (bound z hz) (div_nonneg (Real.exp_pos _).le pos.le)).trans (le_of_eq ?_)
        rw [mul_assoc, mul_div_cancel₀ _ pos.ne', mul_assoc, ← Real.exp_add]
        congr 2
        ring
      · rw [if_neg hz, norm_zero]
        exact right }

theorem cutoffSource_value (live : Live E c) {D : Set ℂ} {f : ℂ → ℂ} {C p : ℝ} (C0 : 0 < C) (p0 : 0 < p)
    (bound : ∀ z ∈ D, ‖f z‖ ≤ C * defectSize (T.geometry.determination sign j) j p z) (x : Fin m × Option (Fin m))
    (hx : Admissible F j x.1 x.2) {z : ℂ} (hz : z ∈ D) : (cutoffSource H live C0 p0 bound x hx).value z =
      f z * (Real.exp (-p * cutoffCost (T.geometry.determination sign j) x.1 x.2 z) /
        defectSize (T.geometry.determination sign j) j p z : ℝ) := if_pos hz

/-- A defect below the size of the band is the sum of its parts, one for each admitted cutoff.
Source: `03-separation.tex:174–205`; `04-calculus.tex:101–127,356–402`. -/
def decomposition (live : Live E c) {a : PacketAtom K} {w : List (ComplexDerivativeSlot (n + k))} {d : DefectDirection (n + k)}
    {C p : ℝ} (C0 : 0 < C) (p0 : 0 < p) (inside : T.sourceRegion H sign j a ⊆ a.domain E)
    (bound : ∀ z ∈ T.sourceRegion H sign j a,
      ‖liftedDefect (a.evaluation E) w d z‖ ≤ C * defectSize (T.geometry.determination sign j) j p z) :
    SourceDecomposition E sign j a w d H where
  count := (admissible F j).card
  source q := cutoffSource H live C0 p0 bound ((admissible F j).equivFin.symm q).val
    (mem_admissible.mp ((admissible F j).equivFin.symm q).property)
  atom_domain := inside
  exact_sum z hz := by
    let S := defectSize (T.geometry.determination sign j) j p z
    have values : ∀ q, (cutoffSource H live C0 p0 bound ((admissible F j).equivFin.symm q).val
        (mem_admissible.mp ((admissible F j).equivFin.symm q).property)).value z =
          liftedDefect (a.evaluation E) w d z * (Real.exp (-p * cutoffCost (T.geometry.determination sign j)
            ((admissible F j).equivFin.symm q).val.1 ((admissible F j).equivFin.symm q).val.2 z) / S : ℝ) := fun q =>
      cutoffSource_value H live C0 p0 bound _ _ hz
    rw [Finset.sum_congr rfl fun q _ => values q, ← Finset.mul_sum, ← Complex.ofReal_sum, ← Finset.sum_div,
      Equiv.sum_comp (admissible F j).equivFin.symm fun x : admissible F j =>
        Real.exp (-p * cutoffCost (T.geometry.determination sign j) x.val.1 x.val.2 z),
      Finset.sum_coe_sort (admissible F j) fun x => Real.exp (-p * cutoffCost (T.geometry.determination sign j) x.1 x.2 z)]
    change _ = _ * ((S / S : ℝ) : ℂ)
    by_cases zero : S = 0
    · have : ‖liftedDefect (a.evaluation E) w d z‖ ≤ 0 := (bound z hz).trans_eq (by rw [show defectSize _ j p z = 0 from zero, mul_zero])
      rw [norm_le_zero_iff.mp this, zero_mul]
    · rw [div_self zero, Complex.ofReal_one, mul_one]
  root_count first := Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun x hx => by
    have := Fin.lt_def.mp (mem_admissible.mp hx).earlier
    omega)

end Sources

#print axioms exists_input_loss
#print axioms exists_path_loss
#print axioms decomposition

end Hilbert16.CleanRoom.ScaleLoss
