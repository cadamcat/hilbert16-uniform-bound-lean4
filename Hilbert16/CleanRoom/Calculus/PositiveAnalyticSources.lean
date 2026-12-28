import Hilbert16.AnalyticOperations.LiftedRepresentatives
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedPrefixSupport
import Hilbert16.AnalyticOperations.Pending.PacketCoreCompiler.CompletedRawTaylorRepresentatives
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AnalyticCompiler.OperationData
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticCore
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticDefects
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticEvaluate
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticGrowth
import Hilbert16.CleanRoom.Calculus.PositiveAnalyticLetters
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.Retest.PrefixSupport
/-! # The supported sources of the defects of the analytic output

A member's cutoff rule is a cutoff rule of the output, with the same region and cost baseline,
so every supported source of a member is a supported source of the output. By the defect
identity, the defect of an output raw at every point of its paid region is the sum, over the
completed words, the members' zero prefixes and letters and the splittings of the derivative
word, of an explicit coefficient times a defect of a member, and that defect is the sum of the
member's supported sources. Each coefficient times each member source is a supported source of
the output of the same mechanism and cost, with a fixed fraction of the precision, as soon as the
coefficient's logarithmic size is at most the remaining fraction of the precision times the cost.
Source: `03-separation.tex:174–205`, `04-calculus.tex:101–127,407–452,623–652`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.PositiveAnalytic

open Set Filter Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.AnalyticOperations
open scoped Topology BigOperators

variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {A : PacketTuple C s} {B : ∀ i, ZeroCoefficientData (A.core i)}

/-! ## The input of a test -/

/-- The input of a test is holomorphic where its ordinary coordinates and its path are. -/
theorem input_analyticAt_of_mem {Rq : PacketRequest m n k b} (T : PacketTest F n b Rq) {z : ℂ}
    (hord : z ∈ T.ordinary.domain) (hpath : z ∈ T.path.domain) : AnalyticAt ℂ T.input z := by
  rw [analyticAt_pi_iff]
  intro i
  refine Fin.addCases (fun a => ?_) (fun c => ?_) i
  · apply AnalyticAt.congr (analyticAt_pi_iff.mp (T.ordinary.holomorphic z hord) a)
    apply EventuallyEq.of_eq
    ext w
    simp [PacketTest.input, Fin.append_left]
  · apply AnalyticAt.congr ((analyticAt_pi_iff.mp (T.path.freeLog_analytic z hpath) c).cexp')
    apply EventuallyEq.of_eq
    ext w
    simp [PacketTest.input, Fin.append_right]

/-! ## A source times a factor -/

section Factor

variable {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq} {C' : PacketCore Tag F n b}
  {E' : PacketEvaluation C' T} {sign : Bool} {j : Fin m} {Hth : RateThreshold m}

/-- A supported source times a factor whose logarithmic size, where the source does not vanish,
is at most the fraction `1 - lam` of its precision times its cost plus `c`: a supported source of
the same mechanism and cost, with precision `lam` times the old one and prefactor `e^c` times the
old one. -/
def factorSource (src : PacketSource E' sign j Hth) (f : ℂ → ℂ) (lam : ℝ) (hlam : 0 < lam) (c : ℝ)
    (hf : ∀ z ∈ (T.geometry.room sign j).domain, Hth.Ready T.path z.re → src.value z ≠ 0 →
      logPlusNorm (f z) ≤ (1 - lam) * src.precision * src.cost z + c) :
    PacketSource E' sign j Hth where
  mechanism := src.mechanism
  value := fun z => f z * src.value z
  support := fun z hz => src.support (fun h => hz (by simp [h]))
  cost := src.cost
  costLower := src.costLower
  costLower_positive := src.costLower_positive
  cost_comparison := fun z hz hr hv => src.cost_comparison z hz hr (fun h => hv (by simp [h]))
  cost_positive := fun z hz hr hv => src.cost_positive z hz hr (fun h => hv (by simp [h]))
  prefactor := src.prefactor * Real.exp c
  prefactor_positive := mul_pos src.prefactor_positive (Real.exp_pos c)
  precision := lam * src.precision
  precision_positive := mul_pos hlam src.precision_positive
  estimate := by
    intro z hz hr
    show ‖f z * src.value z‖ ≤ src.prefactor * Real.exp c * Real.exp (-(lam * src.precision) * src.cost z)
    by_cases hv : src.value z = 0
    · simp only [hv, mul_zero, norm_zero]
      exact (mul_pos (mul_pos src.prefactor_positive (Real.exp_pos c)) (Real.exp_pos _)).le
    · have hfn : ‖f z‖ ≤ Real.exp ((1 - lam) * src.precision * src.cost z + c) :=
        (norm_le_exp_logPlusNorm (f z)).trans (Real.exp_le_exp.mpr (hf z hz hr hv))
      rw [norm_mul]
      calc ‖f z‖ * ‖src.value z‖
          ≤ Real.exp ((1 - lam) * src.precision * src.cost z + c) *
              (src.prefactor * Real.exp (-src.precision * src.cost z)) :=
            mul_le_mul hfn (src.estimate z hz hr) (norm_nonneg _) (Real.exp_pos _).le
        _ = src.prefactor * Real.exp (((1 - lam) * src.precision * src.cost z + c) +
              (-src.precision * src.cost z)) := by
            rw [show Real.exp ((1 - lam) * src.precision * src.cost z + c) *
                  (src.prefactor * Real.exp (-src.precision * src.cost z)) =
                src.prefactor * (Real.exp ((1 - lam) * src.precision * src.cost z + c) *
                  Real.exp (-src.precision * src.cost z)) by ring, ← Real.exp_add]
        _ = src.prefactor * Real.exp c * Real.exp (-(lam * src.precision) * src.cost z) := by
            rw [show ((1 - lam) * src.precision * src.cost z + c) + (-src.precision * src.cost z)
                = -(lam * src.precision) * src.cost z + c by ring, Real.exp_add]
            ring

end Factor

/-! ## Member sources as sources of the output -/

section Transport

variable (H : RegularOperation A B) (rm : Room A H.domain)

/-- A source mechanism of a member as a mechanism of the output: a member's cutoff rule is a
cutoff rule of the output. -/
def memberMechanism (e : Fin s) {j : Fin m} :
    SourceMechanism (A.core e) j → SourceMechanism (core H rm) j
  | .cutoff c r hr hd hl cos hc =>
      .cutoff (show (core H rm).Cutoff from Sum.inr ⟨e, c⟩) r hr hd hl cos hc
  | .join i h => .join i h

theorem memberMechanism_joinIndex (e : Fin s) {j : Fin m} (μ : SourceMechanism (A.core e) j) :
    (memberMechanism H rm e μ).joinIndex = μ.joinIndex := by
  cases μ <;> rfl

theorem memberMechanism_baseline {Rq : PacketRequest m n k b} (T : PacketTest F n b Rq)
    (sign : Bool) (e : Fin s) {j : Fin m} (μ : SourceMechanism (A.core e) j) :
    (memberMechanism H rm e μ).baseline sign T = μ.baseline sign T := by
  cases μ with
  | cutoff c r hr hd hl cos hc => cases cos <;> rfl
  | join i h => rfl

variable {Rq : PacketRequest m n k b} (T : PacketTest F n b Rq) (E : PacketEvaluation C T)
  (members : ∀ i, PacketEvaluation (A.core i) T) (window : RateThreshold m)
  (ready : ∀ᶠ u in atTop, window.Ready T.path u)
  (covers : ∀ sign α z, T.InWindow window z.re → T.MainDemandAt Rq sign α z →
    z ∈ outputDomain H T E members sign α)

theorem memberMechanism_region (sign : Bool) (e : Fin s) {j : Fin m}
    (μ : SourceMechanism (A.core e) j) :
    (memberMechanism H rm e μ).region (evaluation H rm T E members window ready covers) sign =
      μ.region (members e) sign := by
  cases μ <;> rfl

/-- A member's supported source is a supported source of the output, with the same value, cost
and constants. -/
def memberSource {sign : Bool} {j : Fin m} {Hth : RateThreshold m} (e : Fin s)
    (src : PacketSource (members e) sign j Hth) :
    PacketSource (evaluation H rm T E members window ready covers) sign j Hth where
  mechanism := memberMechanism H rm e src.mechanism
  value := src.value
  support := by
    rw [memberMechanism_region]
    exact src.support
  cost := src.cost
  costLower := src.costLower
  costLower_positive := src.costLower_positive
  cost_comparison := fun z hz hr hv => by
    rw [memberMechanism_baseline]
    exact src.cost_comparison z hz hr hv
  cost_positive := src.cost_positive
  prefactor := src.prefactor
  prefactor_positive := src.prefactor_positive
  precision := src.precision
  precision_positive := src.precision_positive
  estimate := src.estimate

end Transport

/-! ## Two families of sources make a decomposition -/

section Combine

variable {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq} {C' : PacketCore Tag F n b}
  {E' : PacketEvaluation C' T} {sign : Bool} {j : Fin m} {a : PacketAtom C'}
  {word : List (ComplexDerivativeSlot (n + k))} {dir : DefectDirection (n + k)}
  {Hth : RateThreshold m}

/-- Two finite families of supported sources whose sum is the defect on the paid region form a
source decomposition; each of its sources is one of the given ones. -/
theorem exists_sourceDecomposition_two {κ₀ κ₁ : Type} [Fintype κ₀] [Fintype κ₁]
    (c₀ : κ₀ → ℕ) (c₁ : κ₁ → ℕ) (s₀ : ∀ x, Fin (c₀ x) → PacketSource E' sign j Hth)
    (s₁ : ∀ x, Fin (c₁ x) → PacketSource E' sign j Hth)
    (hdom : T.sourceRegion Hth sign j a ⊆ a.domain E')
    (hsum : ∀ z ∈ T.sourceRegion Hth sign j a, liftedDefect (a.evaluation E') word dir z =
      ∑ x, ∑ r, (s₀ x r).value z + ∑ x, ∑ r, (s₁ x r).value z)
    (hroot : j.val = 0 → (∀ x, c₀ x = 0) ∧ ∀ x, c₁ x = 0)
    (P : PacketSource E' sign j Hth → Prop) (hP₀ : ∀ x r, P (s₀ x r)) (hP₁ : ∀ x r, P (s₁ x r)) :
    ∃ D : SourceDecomposition E' sign j a word dir Hth,
      D.count = ∑ x, c₀ x + ∑ x, c₁ x ∧ ∀ q, P (D.source q) := by
  have hcard : Fintype.card ((Σ x : κ₀, Fin (c₀ x)) ⊕ (Σ x : κ₁, Fin (c₁ x))) =
      ∑ x, c₀ x + ∑ x, c₁ x := by
    rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  have hall : ∀ y : (Σ x : κ₀, Fin (c₀ x)) ⊕ (Σ x : κ₁, Fin (c₁ x)),
      P (Sum.elim (fun y => s₀ y.1 y.2) (fun y => s₁ y.1 y.2) y) := by
    rintro (⟨x, r⟩ | ⟨x, r⟩)
    · exact hP₀ x r
    · exact hP₁ x r
  refine ⟨{ count := Fintype.card ((Σ x : κ₀, Fin (c₀ x)) ⊕ (Σ x : κ₁, Fin (c₁ x)))
            source := fun q => Sum.elim (fun y => s₀ y.1 y.2) (fun y => s₁ y.1 y.2)
              ((Fintype.equivFin ((Σ x : κ₀, Fin (c₀ x)) ⊕ (Σ x : κ₁, Fin (c₁ x)))).symm q)
            atom_domain := hdom
            exact_sum := ?_
            root_count := ?_ }, hcard,
    fun q => hall ((Fintype.equivFin ((Σ x : κ₀, Fin (c₀ x)) ⊕ (Σ x : κ₁, Fin (c₁ x)))).symm q)⟩
  · intro z hz
    rw [hsum z hz]
    symm
    calc ∑ q : Fin (Fintype.card ((Σ x : κ₀, Fin (c₀ x)) ⊕ (Σ x : κ₁, Fin (c₁ x)))),
          (Sum.elim (fun y => s₀ y.1 y.2) (fun y => s₁ y.1 y.2)
            ((Fintype.equivFin ((Σ x : κ₀, Fin (c₀ x)) ⊕ (Σ x : κ₁, Fin (c₁ x)))).symm q)).value z
        = ∑ y : (Σ x : κ₀, Fin (c₀ x)) ⊕ (Σ x : κ₁, Fin (c₁ x)),
            (Sum.elim (fun y => s₀ y.1 y.2) (fun y => s₁ y.1 y.2) y).value z :=
          Equiv.sum_comp (Fintype.equivFin ((Σ x : κ₀, Fin (c₀ x)) ⊕ (Σ x : κ₁, Fin (c₁ x)))).symm
            (fun y : (Σ x : κ₀, Fin (c₀ x)) ⊕ (Σ x : κ₁, Fin (c₁ x)) =>
              (Sum.elim (fun y : Σ x : κ₀, Fin (c₀ x) => s₀ y.1 y.2)
                (fun y : Σ x : κ₁, Fin (c₁ x) => s₁ y.1 y.2) y).value z)
      _ = ∑ x, ∑ r, (s₀ x r).value z + ∑ x, ∑ r, (s₁ x r).value z := by
          rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
          rfl
  · intro hj
    rw [hcard]
    obtain ⟨h₀, h₁⟩ := hroot hj
    simp only [h₀, h₁, Finset.sum_const_zero, add_zero]

end Combine

/-! ## The coefficients of the defect of an output raw -/

section Coefficients

variable (H : RegularOperation A B) (rm : Room A H.domain) {Rq : PacketRequest m n k b}
  {T : PacketTest F n b Rq}

/-- The points at which the defect identity of an output raw holds: the output's raw, the
members' zero prefixes and the letters of the completed words are covered, and the zero-prefix
tuple lies in the operation's domain. -/
def DefectPoint (Eout : PacketEvaluation (core H rm) T)
    (members : ∀ i, PacketEvaluation (A.core i) T) (sign : Bool) (d : Fin (m + 1))
    (α : Space d.val) (z : ℂ) : Prop :=
  z ∈ Eout.domain sign ⟨d, α⟩ ∧ (∀ i, z ∈ (members i).domain sign ⟨d, 0⟩) ∧
    (∀ i, ∀ ν ∈ wordLetters A sign d α i,
      z ∈ (members i).domain sign ⟨d, exponentCoordinates d.val ν⟩) ∧
    (fun i => ((members i).raw sign ⟨d, 0⟩).jet [] z) ∈ H.domain

variable (Eout : PacketEvaluation (core H rm) T) (members : ∀ i, PacketEvaluation (A.core i) T)
  (sign : Bool) (d : Fin (m + 1)) (α : Space d.val)
  (hL : ∀ i (ν : Space d.val), ((members i).raw sign ⟨d, ν⟩).lift = (Eout.raw sign ⟨d, α⟩).lift)

/-- A representative of the output raw at a point of the defect identity. -/
def defectRep {z : ℂ} (h : DefectPoint H rm Eout members sign d α z) :
    CompletedRawTaylorRepresentative A sign d α :=
  Classical.choose (raw_defect_at H rm Eout members sign d α h.1 hL h.2.1 h.2.2.1 h.2.2.2)

theorem defectRep_mem {z : ℂ} (h : DefectPoint H rm Eout members sign d α z) :
    T.input z ∈ (defectRep H rm Eout members sign d α hL h).domain H.domain :=
  (Classical.choose_spec (raw_defect_at H rm Eout members sign d α h.1 hL h.2.1 h.2.2.1
    h.2.2.2)).1

theorem defectRep_tuple {z : ℂ} (h : DefectPoint H rm Eout members sign d α z) (i : Fin s)
    (w : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet w (fun x => (defectRep H rm Eout members sign d α hL h).base.tuple x i)
      (T.input z) = ((members i).raw sign ⟨d, 0⟩).jet w z :=
  (Classical.choose_spec (raw_defect_at H rm Eout members sign d α h.1 hL h.2.1 h.2.2.1
    h.2.2.2)).2.1 i w

theorem defectRep_factor {z : ℂ} (h : DefectPoint H rm Eout members sign d α z)
    (p : CompletedPrefixTaylorIndex A sign d α) (q : Fin p.1.val.length)
    (w : List (ComplexDerivativeSlot (n + k))) :
    complexIndependentJet w (factorValue (defectRep H rm Eout members sign d α hL h) p q)
      (T.input z) =
      ((members (p.2.val q)).raw sign ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩).jet w z :=
  (Classical.choose_spec (raw_defect_at H rm Eout members sign d α h.1 hL h.2.1 h.2.2.1
    h.2.2.2)).2.2.1 p q w

variable (w : List (ComplexDerivativeSlot (n + k)))

/-- The coefficient of a member's zero-prefix defect in the defect of an output raw. -/
def outputCoefZero (p : CompletedPrefixTaylorIndex A sign d α) (i : Fin s)
    (t : Fin (wordSplits w).length) (z : ℂ) : ℂ := by
  classical
  exact if h : DefectPoint H rm Eout members sign d α z then
    complexIndependentJet ((wordSplits w)[t.1]'t.2).1
      (defectCoefZero (defectRep H rm Eout members sign d α hL h) H.value p i) (T.input z)
  else 0

/-- The coefficient of a member's letter defect in the defect of an output raw. -/
def outputCoefFactor (p : CompletedPrefixTaylorIndex A sign d α) (q : Fin p.1.val.length)
    (t : Fin (wordSplits w).length) (z : ℂ) : ℂ := by
  classical
  exact if h : DefectPoint H rm Eout members sign d α z then
    complexIndependentJet ((wordSplits w)[t.1]'t.2).1
      (defectCoefFactor (defectRep H rm Eout members sign d α hL h) H.value p q) (T.input z)
  else 0

theorem outputCoefZero_eq {z : ℂ} (h : DefectPoint H rm Eout members sign d α z)
    (p : CompletedPrefixTaylorIndex A sign d α) (i : Fin s) (t : Fin (wordSplits w).length) :
    outputCoefZero H rm Eout members sign d α hL w p i t z =
      complexIndependentJet ((wordSplits w)[t.1]'t.2).1
        (defectCoefZero (defectRep H rm Eout members sign d α hL h) H.value p i) (T.input z) := by
  unfold outputCoefZero
  rw [dif_pos h]

theorem outputCoefFactor_eq {z : ℂ} (h : DefectPoint H rm Eout members sign d α z)
    (p : CompletedPrefixTaylorIndex A sign d α) (q : Fin p.1.val.length)
    (t : Fin (wordSplits w).length) :
    outputCoefFactor H rm Eout members sign d α hL w p q t z =
      complexIndependentJet ((wordSplits w)[t.1]'t.2).1
        (defectCoefFactor (defectRep H rm Eout members sign d α hL h) H.value p q)
        (T.input z) := by
  unfold outputCoefFactor
  rw [dif_pos h]

theorem outputCoefZero_of_not {z : ℂ} (h : ¬ DefectPoint H rm Eout members sign d α z)
    (p : CompletedPrefixTaylorIndex A sign d α) (i : Fin s) (t : Fin (wordSplits w).length) :
    outputCoefZero H rm Eout members sign d α hL w p i t z = 0 := by
  unfold outputCoefZero
  rw [dif_neg h]

theorem outputCoefFactor_of_not {z : ℂ} (h : ¬ DefectPoint H rm Eout members sign d α z)
    (p : CompletedPrefixTaylorIndex A sign d α) (q : Fin p.1.val.length)
    (t : Fin (wordSplits w).length) :
    outputCoefFactor H rm Eout members sign d α hL w p q t z = 0 := by
  unfold outputCoefFactor
  rw [dif_neg h]

/-- **The defect of an output raw with indexed coefficients**, in either direction (along the
path where the input is holomorphic). -/
theorem raw_defect_fin (dir : DefectDirection (n + k)) {z : ℂ}
    (h : DefectPoint H rm Eout members sign d α z)
    (hinput : dir = .path → DifferentiableAt ℂ T.input z) :
    liftedDefect (Eout.raw sign ⟨d, α⟩) w dir z =
      ∑ p : CompletedPrefixTaylorIndex A sign d α,
        ((∑ i, ∑ t : Fin (wordSplits w).length,
            outputCoefZero H rm Eout members sign d α hL w p i t z *
              liftedDefect ((members i).raw sign ⟨d, 0⟩) ((wordSplits w)[t.1]'t.2).2 dir z) +
          ∑ q, ∑ t : Fin (wordSplits w).length,
            outputCoefFactor H rm Eout members sign d α hL w p q t z *
              liftedDefect ((members (p.2.val q)).raw sign
                ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩) ((wordSplits w)[t.1]'t.2).2 dir z) := by
  have hspec := Classical.choose_spec
    (raw_defect_at H rm Eout members sign d α h.1 hL h.2.1 h.2.2.1 h.2.2.2)
  have hid : liftedDefect (Eout.raw sign ⟨d, α⟩) w dir z =
      ∑ p : CompletedPrefixTaylorIndex A sign d α,
        ((∑ i, ((wordSplits w).map fun uv =>
            complexIndependentJet uv.1
              (defectCoefZero (defectRep H rm Eout members sign d α hL h) H.value p i) (T.input z) *
              liftedDefect ((members i).raw sign ⟨d, 0⟩) uv.2 dir z).sum) +
          ∑ q, ((wordSplits w).map fun uv =>
            complexIndependentJet uv.1
              (defectCoefFactor (defectRep H rm Eout members sign d α hL h) H.value p q)
              (T.input z) *
              liftedDefect ((members (p.2.val q)).raw sign
                ⟨d, exponentCoordinates d.val (p.1.val.get q)⟩) uv.2 dir z).sum) := by
    cases dir with
    | independent c => exact hspec.2.2.2.1 w c
    | path => exact hspec.2.2.2.2 (hinput rfl) w
  rw [hid]
  simp only [outputCoefZero_eq H rm Eout members sign d α hL w h,
    outputCoefFactor_eq H rm Eout members sign d α hL w h, ← Fin.sum_univ_fun_getElem]

end Coefficients

/-! ## The source decomposition of an output raw -/

section Decomposition

variable (H : RegularOperation A B) (rm : Room A H.domain) {Rq : PacketRequest m n k b}
  (T : PacketTest F n b Rq) (E : PacketEvaluation C T)
  (members : ∀ i, PacketEvaluation (A.core i) T) (window : RateThreshold m)
  (ready : ∀ᶠ u in atTop, window.Ready T.path u)
  (covers : ∀ sign α z, T.InWindow window z.re → T.MainDemandAt Rq sign α z →
    z ∈ outputDomain H T E members sign α)

/-- **The sources of the defect of an output raw.** Suppose that at every paid point of the raw
`⟨j, α⟩` the defect identity holds, that the members' zero prefixes and letters are paid there,
and that the members' defects at the sub-words of the word have source decompositions. If each
coefficient is small against the cost of each member source it multiplies, the products of the
coefficients and the members' sources form a source decomposition of the output raw; each of
its sources is a coefficient times a member source of the same mechanism and cost, precision
`lam` times the member's and prefactor `e^c` times the member's. -/
theorem raw_sourceDecomposition (sign : Bool) (j : Fin m) (α : Space j.val)
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k))
    (Hth : RateThreshold m)
    (hL : ∀ i (ν : Space j.castSucc.val), ((members i).raw sign ⟨j.castSucc, ν⟩).lift =
      ((evaluation H rm T E members window ready covers).raw sign ⟨j.castSucc, α⟩).lift)
    (hpt : ∀ z ∈ T.sourceRegion Hth sign j
        (PacketAtom.raw sign ⟨j.castSucc, α⟩ : PacketAtom (core H rm)),
      DefectPoint H rm (evaluation H rm T E members window ready covers) members sign
        j.castSucc α z)
    (D₀ : ∀ (i : Fin s) (t : Fin (wordSplits w).length),
      SourceDecomposition (members i) sign j (.raw sign ⟨j.castSucc, 0⟩)
        ((wordSplits w)[t.1]'t.2).2 dir Hth)
    (D₁ : ∀ (p : CompletedPrefixTaylorIndex A sign j.castSucc α) (q : Fin p.1.val.length)
      (t : Fin (wordSplits w).length),
      SourceDecomposition (members (p.2.val q)) sign j
        (.raw sign ⟨j.castSucc, exponentCoordinates j.castSucc.val (p.1.val.get q)⟩)
        ((wordSplits w)[t.1]'t.2).2 dir Hth)
    (hsub₀ : ∀ z ∈ T.sourceRegion Hth sign j
        (PacketAtom.raw sign ⟨j.castSucc, α⟩ : PacketAtom (core H rm)), ∀ i,
      z ∈ T.sourceRegion Hth sign j (PacketAtom.raw sign ⟨j.castSucc, 0⟩ : PacketAtom (A.core i)))
    (hsub₁ : ∀ z ∈ T.sourceRegion Hth sign j
        (PacketAtom.raw sign ⟨j.castSucc, α⟩ : PacketAtom (core H rm)),
      ∀ (p : CompletedPrefixTaylorIndex A sign j.castSucc α) (q : Fin p.1.val.length),
      z ∈ T.sourceRegion Hth sign j (PacketAtom.raw sign
        ⟨j.castSucc, exponentCoordinates j.castSucc.val (p.1.val.get q)⟩ :
          PacketAtom (A.core (p.2.val q))))
    (lam c : ℝ) (hlam : 0 < lam)
    (hcoef₀ : ∀ p i t (r : Fin (D₀ i t).count), ∀ z ∈ (T.geometry.room sign j).domain,
      Hth.Ready T.path z.re → ((D₀ i t).source r).value z ≠ 0 →
      logPlusNorm (outputCoefZero H rm (evaluation H rm T E members window ready covers) members
          sign j.castSucc α hL w p i t z) ≤
        (1 - lam) * ((D₀ i t).source r).precision * ((D₀ i t).source r).cost z + c)
    (hcoef₁ : ∀ p q t (r : Fin (D₁ p q t).count), ∀ z ∈ (T.geometry.room sign j).domain,
      Hth.Ready T.path z.re → ((D₁ p q t).source r).value z ≠ 0 →
      logPlusNorm (outputCoefFactor H rm (evaluation H rm T E members window ready covers)
          members sign j.castSucc α hL w p q t z) ≤
        (1 - lam) * ((D₁ p q t).source r).precision * ((D₁ p q t).source r).cost z + c) :
    ∃ D : SourceDecomposition (evaluation H rm T E members window ready covers) sign j
        (.raw sign ⟨j.castSucc, α⟩) w dir Hth,
      D.count = ∑ x : CompletedPrefixTaylorIndex A sign j.castSucc α × Fin s ×
          Fin (wordSplits w).length, (D₀ x.2.1 x.2.2).count +
        ∑ x : (Σ p : CompletedPrefixTaylorIndex A sign j.castSucc α,
          Fin p.1.val.length × Fin (wordSplits w).length), (D₁ x.1 x.2.1 x.2.2).count ∧
      ∀ q, ∃ (e : Fin s) (src : PacketSource (members e) sign j Hth) (f : ℂ → ℂ),
        ((∃ t r, HEq src ((D₀ e t).source r)) ∨
          ∃ p q' t r, p.2.val q' = e ∧ HEq src ((D₁ p q' t).source r)) ∧
        ∃ hf, D.source q = factorSource
          (memberSource H rm T E members window ready covers e src) f lam hlam c hf := by
  refine exists_sourceDecomposition_two
    (fun x : CompletedPrefixTaylorIndex A sign j.castSucc α × Fin s × Fin (wordSplits w).length =>
      (D₀ x.2.1 x.2.2).count)
    (fun x : (Σ p : CompletedPrefixTaylorIndex A sign j.castSucc α,
        Fin p.1.val.length × Fin (wordSplits w).length) => (D₁ x.1 x.2.1 x.2.2).count)
    (fun x r => factorSource (memberSource H rm T E members window ready covers x.2.1
        ((D₀ x.2.1 x.2.2).source r))
      (outputCoefZero H rm (evaluation H rm T E members window ready covers) members sign
        j.castSucc α hL w x.1 x.2.1 x.2.2) lam hlam c (hcoef₀ x.1 x.2.1 x.2.2 r))
    (fun x r => factorSource (memberSource H rm T E members window ready covers (x.1.2.val x.2.1)
        ((D₁ x.1 x.2.1 x.2.2).source r))
      (outputCoefFactor H rm (evaluation H rm T E members window ready covers) members sign
        j.castSucc α hL w x.1 x.2.1 x.2.2) lam hlam c (hcoef₁ x.1 x.2.1 x.2.2 r))
    (fun z hz => (hpt z hz).1) ?_ ?_
    (fun S => ∃ (e : Fin s) (src : PacketSource (members e) sign j Hth) (f : ℂ → ℂ),
        ((∃ t r, HEq src ((D₀ e t).source r)) ∨
          ∃ p q' t r, p.2.val q' = e ∧ HEq src ((D₁ p q' t).source r)) ∧
        ∃ hf, S = factorSource
          (memberSource H rm T E members window ready covers e src) f lam hlam c hf) ?_ ?_
  · intro z hz
    have h := hpt z hz
    have hinput : dir = .path → DifferentiableAt ℂ T.input z := fun _ =>
      (input_analyticAt_of_mem T h.1.1.1.1 h.1.1.1.2).differentiableAt
    refine (raw_defect_fin H rm (evaluation H rm T E members window ready covers) members sign
      j.castSucc α hL w dir h hinput).trans ?_
    have h₀ : ∀ i (t : Fin (wordSplits w).length),
        liftedDefect ((members i).raw sign ⟨j.castSucc, 0⟩) ((wordSplits w)[t.1]'t.2).2 dir z =
          ∑ r, ((D₀ i t).source r).value z := fun i t =>
      (D₀ i t).exact_sum z (hsub₀ z hz i)
    have h₁ : ∀ (p : CompletedPrefixTaylorIndex A sign j.castSucc α) (q : Fin p.1.val.length)
        (t : Fin (wordSplits w).length),
        liftedDefect ((members (p.2.val q)).raw sign
          ⟨j.castSucc, exponentCoordinates j.castSucc.val (p.1.val.get q)⟩)
            ((wordSplits w)[t.1]'t.2).2 dir z = ∑ r, ((D₁ p q t).source r).value z :=
      fun p q t => (D₁ p q t).exact_sum z (hsub₁ z hz p q)
    rw [Fintype.sum_sigma (α := fun p : CompletedPrefixTaylorIndex A sign j.castSucc α =>
      Fin p.1.val.length × Fin (wordSplits w).length)]
    simp only [h₀, h₁, Finset.mul_sum, Finset.sum_add_distrib, Fintype.sum_prod_type]
    rfl
  · intro hj
    exact ⟨fun x => (D₀ x.2.1 x.2.2).root_count hj, fun x => (D₁ x.1 x.2.1 x.2.2).root_count hj⟩
  · intro x r
    exact ⟨x.2.1, (D₀ x.2.1 x.2.2).source r, _, Or.inl ⟨x.2.2, r, HEq.rfl⟩, _, rfl⟩
  · intro x r
    exact ⟨x.1.2.val x.2.1, (D₁ x.1 x.2.1 x.2.2).source r, _,
      Or.inr ⟨x.1, x.2.1, x.2.2, r, rfl, HEq.rfl⟩, _, rfl⟩

end Decomposition

#print axioms factorSource
#print axioms memberSource
#print axioms exists_sourceDecomposition_two
#print axioms raw_defect_fin
#print axioms raw_sourceDecomposition

end Hilbert16.CleanRoom.PositiveAnalytic
