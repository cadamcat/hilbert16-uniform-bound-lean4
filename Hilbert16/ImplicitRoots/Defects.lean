import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorDefect
import Hilbert16.Blueprint.FlagCalculus.ComplexRootJets.ComplexVectorJet
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ImplicitRoots.ComplexGraph
import Hilbert16.ImplicitRoots.ComplexJets
import Hilbert16.ImplicitRoots.Frames
/-!
# Anti-Cauchy–Riemann defects of implicit graphs

The anti-Cauchy–Riemann defect of a real linear map `u` is `u (I x) - I u x`.
Differentiated defects are the iterated derivative with its last argument
twisted by `I`. Applying this operator to the differentiated implicit equation
expresses every graph defect through ambient defects of the equation, with
otherwise bounded factors.
-/

noncomputable section

namespace Hilbert16.ImplicitRoots

open Set Filter Metric
open scoped Topology ContDiff
open Hilbert16.Blueprint

variable {p q : ℕ}

/-- Multiplication by `I` as a real linear map. -/
def jmap (n : ℕ) : ComplexSpace n →L[ℝ] ComplexSpace n :=
  (Complex.I • ContinuousLinearMap.id ℂ (ComplexSpace n)).restrictScalars ℝ

@[simp] theorem jmap_apply {n : ℕ} (x : ComplexSpace n) : jmap n x = Complex.I • x := rfl

/-- The anti-Cauchy–Riemann part of a real linear map. -/
def anti {a b : ℕ} (u : ComplexSpace a →L[ℝ] ComplexSpace b) : ComplexSpace a →L[ℝ] ComplexSpace b :=
  u.comp (jmap a) - (jmap b).comp u

@[simp] theorem anti_apply {a b : ℕ} (u : ComplexSpace a →L[ℝ] ComplexSpace b)
    (x : ComplexSpace a) : anti u x = u (Complex.I • x) - Complex.I • u x := rfl

theorem anti_I {a b : ℕ} (u : ComplexSpace a →L[ℝ] ComplexSpace b) (x : ComplexSpace a) :
    anti u (Complex.I • x) = -(Complex.I • anti u x) := by
  simp only [anti_apply, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
  abel

theorem norm_I_smul {n : ℕ} (x : ComplexSpace n) : ‖Complex.I • x‖ = ‖x‖ := by
  rw [norm_smul, Complex.norm_I, one_mul]

theorem cSrc_I (y : ComplexSpace p) : cSrc p q (Complex.I • y) = Complex.I • cSrc p q y := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem cUnk_I (x : ComplexSpace q) : cUnk p q (Complex.I • x) = Complex.I • cUnk p q x := by
  funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

/-- The defect of a function in an input coordinate, through its real derivative. -/
def defectFun {n : ℕ} (f : ComplexSpace n → ComplexSpace q) (h : Fin n) :
    ComplexSpace n → ComplexSpace q :=
  fun z => anti (fderiv ℝ f z) (Pi.single h 1)

theorem complexVectorDefect_eq {n : ℕ} {f : ComplexSpace n → ComplexSpace q} {z : ComplexSpace n}
    (hf : DifferentiableAt ℝ f z) (h : Fin n) :
    complexVectorDefect h f z = defectFun f h z := by
  funext j
  have hcomp : ∀ v, fderiv ℝ (fun w => f w j) z v = fderiv ℝ f z v j := by
    intro v
    have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℂ) j).hasFDerivAt.comp z
      hf.hasFDerivAt).fderiv
    rw [show (fun w => f w j) = ⇑(ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin q => ℂ) j) ∘ f from rfl, this]
    rfl
  simp only [complexVectorDefect, inputDefect, complexIndependentJet, if_true,
    Bool.false_eq_true, if_false, defectFun, anti_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, hcomp]
  congr 3
  rw [← Pi.single_smul']
  simp

theorem complexIndependentJet_congr {n : ℕ} {f g : ComplexSpace n → ℂ} {O : Set (ComplexSpace n)}
    (hO : IsOpen O) (hfg : EqOn f g O) :
    ∀ word : List (ComplexDerivativeSlot n), EqOn (complexIndependentJet word f)
      (complexIndependentJet word g) O
  | [] => hfg
  | (j, b) :: rest => fun z hz => by
    have hev : complexIndependentJet rest f =ᶠ[𝓝 z] complexIndependentJet rest g := by
      filter_upwards [hO.mem_nhds hz] with w hw
      exact complexIndependentJet_congr hO hfg rest hw
    show fderiv ℝ (complexIndependentJet rest f) z _ = fderiv ℝ (complexIndependentJet rest g) z _
    rw [hev.fderiv_eq]

theorem complexVectorJet_congr {n : ℕ} {f g : ComplexSpace n → ComplexSpace q}
    {O : Set (ComplexSpace n)} (hO : IsOpen O) (hfg : EqOn f g O)
    (word : List (ComplexDerivativeSlot n)) {z : ComplexSpace n} (hz : z ∈ O) :
    complexVectorJet word f z = complexVectorJet word g z := by
  funext j
  exact complexIndependentJet_congr hO (fun w hw => congrFun (hfg hw) j) word hz

/-- Evaluation of the defect of a real linear map at a fixed vector. -/
def antiEval {a b : ℕ} (e : ComplexSpace a) :
    (ComplexSpace a →L[ℝ] ComplexSpace b) →L[ℝ] ComplexSpace b :=
  ContinuousLinearMap.apply ℝ (ComplexSpace b) (Complex.I • e) -
    (jmap b).comp (ContinuousLinearMap.apply ℝ (ComplexSpace b) e)

theorem defectFun_eq_comp {n : ℕ} (f : ComplexSpace n → ComplexSpace q) (h : Fin n) :
    defectFun f h = antiEval (Pi.single h 1) ∘ fun z => fderiv ℝ f z := rfl

theorem defectFun_contDiffOn {n : ℕ} {f : ComplexSpace n → ComplexSpace q}
    {O : Set (ComplexSpace n)} (hO : IsOpen O) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (h : Fin n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (defectFun f h) O := by
  rw [defectFun_eq_comp]
  exact (antiEval _).contDiff.comp_contDiffOn (hf.fderiv_of_isOpen hO le_rfl)

/-- Differentiated defects are twisted iterated derivatives. -/
theorem iteratedFDeriv_defectFun {n : ℕ} {f : ComplexSpace n → ComplexSpace q}
    {O : Set (ComplexSpace n)} (hO : IsOpen O) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (h : Fin n) {j : ℕ}
    {z : ComplexSpace n} (hz : z ∈ O) (m : Fin j → ComplexSpace n) :
    iteratedFDeriv ℝ j (defectFun f h) z m =
      iteratedFDeriv ℝ (j + 1) f z (Fin.snoc m (Complex.I • Pi.single h 1)) -
        Complex.I • iteratedFDeriv ℝ (j + 1) f z (Fin.snoc m (Pi.single h 1)) := by
  have hd : ContDiffAt ℝ j (fun z => fderiv ℝ f z) z :=
    ((hf.fderiv_of_isOpen hO (m := (⊤ : ℕ∞)) (by simp)).contDiffAt
      (hO.mem_nhds hz)).of_le (by simp)
  rw [defectFun_eq_comp, (antiEval (Pi.single h 1)).iteratedFDeriv_comp_left hd le_rfl]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    antiEval, ContinuousLinearMap.sub_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.comp_apply, jmap_apply]
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right]
  simp [Fin.init_snoc, Fin.snoc_last]

/-- Word jets of an actual defect, as twisted iterated derivatives. -/
theorem complexVectorJet_defect_ofFn {n : ℕ} {f : ComplexSpace n → ComplexSpace q}
    {O : Set (ComplexSpace n)} (hO : IsOpen O) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (h : Fin n) {j : ℕ}
    (t : Fin j → ComplexDerivativeSlot n) {z : ComplexSpace n} (hz : z ∈ O) :
    complexVectorJet (List.ofFn t) (complexVectorDefect h f) z =
      iteratedFDeriv ℝ (j + 1) f z
          (Fin.snoc (fun i => (complexFrame n).vec (t i)) (Complex.I • Pi.single h 1)) -
        Complex.I • iteratedFDeriv ℝ (j + 1) f z
          (Fin.snoc (fun i => (complexFrame n).vec (t i)) (Pi.single h 1)) := by
  have hdf : ∀ w ∈ O, DifferentiableAt ℝ f w := fun w hw =>
    (hf.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)
  rw [complexVectorJet_congr hO (fun w hw => complexVectorDefect_eq (hdf w hw) h) _ hz,
    complexVectorJet_ofFn hO ((defectFun_contDiffOn hO hf h).of_le (by simp)) t le_rfl hz,
    iteratedFDeriv_defectFun hO hf h hz]

/-- Word jets of an actual defect along an arbitrary word. -/
theorem complexVectorJet_defect_eq {n : ℕ} {f : ComplexSpace n → ComplexSpace q}
    {O : Set (ComplexSpace n)} (hO : IsOpen O) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O) (h : Fin n)
    (word : List (ComplexDerivativeSlot n)) {z : ComplexSpace n} (hz : z ∈ O) :
    complexVectorJet word (complexVectorDefect h f) z =
      iteratedFDeriv ℝ ((word.map (complexFrame n).vec).length + 1) f z
          (Fin.snoc (fun i => (word.map (complexFrame n).vec).get i)
            (Complex.I • Pi.single h 1)) -
        Complex.I • iteratedFDeriv ℝ ((word.map (complexFrame n).vec).length + 1) f z
          (Fin.snoc (fun i => (word.map (complexFrame n).vec).get i) (Pi.single h 1)) := by
  have hdf : ∀ w ∈ O, DifferentiableAt ℝ f w := fun w hw =>
    (hf.contDiffAt (hO.mem_nhds hw)).differentiableAt (by simp)
  have hsm : ContDiffOn ℝ (word.length : ℕ) (defectFun f h) O :=
    (defectFun_contDiffOn hO hf h).of_le (by simp)
  rw [complexVectorJet_congr hO (fun w hw => complexVectorDefect_eq (hdf w hw) h) _ hz,
    complexVectorJet_eq_dirJet hO hsm word le_rfl z hz,
    dirJet_eq_iteratedFDeriv hO hsm _ (by simp) z hz, iteratedFDeriv_defectFun hO hf h hz]

end Hilbert16.ImplicitRoots
