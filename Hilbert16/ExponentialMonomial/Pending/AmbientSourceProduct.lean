import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.ExponentialMonomial.RemainderJets
import Hilbert16.ExponentialMonomial.SourceJetForms
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Exact differentiated source rule for products -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus
open Set Filter
open scoped Topology

private theorem differentiableAt_sum_mul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*}
    (L : List ι) (A B : ι → V → ℂ) {x : V}
    (hA : ∀ i ∈ L, DifferentiableAt ℝ (A i) x)
    (hB : ∀ i ∈ L, DifferentiableAt ℝ (B i) x) :
    DifferentiableAt ℝ (fun y => (L.map fun i => A i y * B i y).sum) x := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact differentiableAt_const (0 : ℂ)
  | cons i L ih =>
    have hAi : DifferentiableAt ℝ (A i) x := hA i List.mem_cons_self
    have hBi : DifferentiableAt ℝ (B i) x := hB i List.mem_cons_self
    have htail := ih (fun j hj => hA j (List.mem_cons_of_mem i hj))
      (fun j hj => hB j (List.mem_cons_of_mem i hj))
    have hfun : (fun y => ((i :: L).map fun j => A j y * B j y).sum) =
        A i * B i + fun y => (L.map fun j => A j y * B j y).sum := by
      funext y
      simp [List.map_cons, List.sum_cons, Pi.add_apply, Pi.mul_apply]
    rw [hfun]
    exact (hAi.mul hBi).add htail

private theorem fderiv_sum_mul
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : Type*}
    (L : List ι) (A B : ι → V → ℂ) (x v : V)
    (hA : ∀ i ∈ L, DifferentiableAt ℝ (A i) x)
    (hB : ∀ i ∈ L, DifferentiableAt ℝ (B i) x) :
    fderiv ℝ (fun y => (L.map fun i => A i y * B i y).sum) x v =
      (L.map fun i =>
        fderiv ℝ (A i) x v * B i x + A i x * fderiv ℝ (B i) x v).sum := by
  induction L with
  | nil => simp [List.map_nil, List.sum_nil]
  | cons i L ih =>
    have hAi : DifferentiableAt ℝ (A i) x := hA i List.mem_cons_self
    have hBi : DifferentiableAt ℝ (B i) x := hB i List.mem_cons_self
    have hAt : ∀ j ∈ L, DifferentiableAt ℝ (A j) x :=
      fun j hj => hA j (List.mem_cons_of_mem i hj)
    have hBt : ∀ j ∈ L, DifferentiableAt ℝ (B j) x :=
      fun j hj => hB j (List.mem_cons_of_mem i hj)
    have htail : DifferentiableAt ℝ
        (fun y => (L.map fun j => A j y * B j y).sum) x :=
      differentiableAt_sum_mul L A B hAt hBt
    have hfun : (fun y => ((i :: L).map fun j => A j y * B j y).sum) =
        A i * B i + fun y => (L.map fun j => A j y * B j y).sum := by
      funext y
      simp [List.map_cons, List.sum_cons, Pi.add_apply, Pi.mul_apply]
    have hprod : fderiv ℝ (A i * B i) x v =
        fderiv ℝ (A i) x v * B i x + A i x * fderiv ℝ (B i) x v := by
      rw [fderiv_mul hAi hBi, add_apply]
      show A i x • fderiv ℝ (B i) x v + B i x • fderiv ℝ (A i) x v = _
      rw [smul_eq_mul, smul_eq_mul]
      ring
    rw [hfun, fderiv_add (hAi.mul hBi) htail, add_apply, hprod, ih hAt hBt,
      List.map_cons, List.sum_cons]

private theorem list_defect_combine {ι : Type*} (L : List ι)
    (Af Bf Ag Bg F G : ι → ℂ) :
    (L.map fun i => Af i * G i + F i * Ag i).sum -
        Complex.I * (L.map fun i => Bf i * G i + F i * Bg i).sum =
      (L.map fun i =>
        (Af i - Complex.I * Bf i) * G i +
          F i * (Ag i - Complex.I * Bg i)).sum := by
  induction L with
  | nil => simp [List.map_nil, List.sum_nil]
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    calc
      (Af i * G i + F i * Ag i + (L.map fun j => Af j * G j + F j * Ag j).sum) -
          Complex.I * (Bf i * G i + F i * Bg i +
            (L.map fun j => Bf j * G j + F j * Bg j).sum) =
        ((Af i * G i + F i * Ag i) - Complex.I * (Bf i * G i + F i * Bg i)) +
          ((L.map fun j => Af j * G j + F j * Ag j).sum -
            Complex.I * (L.map fun j => Bf j * G j + F j * Bg j).sum) := by ring
      _ = ((Af i * G i + F i * Ag i) - Complex.I * (Bf i * G i + F i * Bg i)) +
          (L.map fun j => (Af j - Complex.I * Bf j) * G j +
            F j * (Ag j - Complex.I * Bg j)).sum := by rw [ih]
      _ = ((Af i - Complex.I * Bf i) * G i + F i * (Ag i - Complex.I * Bg i)) +
          (L.map fun j => (Af j - Complex.I * Bf j) * G j +
            F j * (Ag j - Complex.I * Bg j)).sum := by ring

/-- Expand the ambient product jet over the ordered word splits, then take
its two directional derivatives along the supplied input. The ordinary
complex product rule preserves the source terms, rather than only proving
that they vanish. Local smooth jets and differentiability of the input
justify the finite sum and product derivatives.
Source: 04-calculus.tex:356–367,407–452. -/
theorem ambientSourceDefect_mul {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U)
    (vIm vRe : V) (input : V → ComplexSpace d) (x : V)
    (hx : input x ∈ U) (hinput : DifferentiableAt ℝ input x)
    (word : List (ComplexDerivativeSlot d)) :
    ambientSourceDefect vIm vRe input x (fun y => f y * g y) word =
      ((wordSplits word).map fun uv =>
        ambientSourceDefect vIm vRe input x f uv.1 * complexIndependentJet uv.2 g (input x) +
          complexIndependentJet uv.1 f (input x) * ambientSourceDefect vIm vRe input x g uv.2).sum := by
  have hjet : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u f) y := by
    intro u y hy
    exact ((independentJet_smooth hU hf u).contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp)
  have hjetg : ∀ u y, y ∈ U → DifferentiableAt ℝ (complexIndependentJet u g) y := by
    intro u y hy
    exact ((independentJet_smooth hU hg u).contDiffAt (hU.mem_nhds hy)).differentiableAt
      (by simp)
  have hpt : ∀ z ∈ U,
      complexIndependentJet word (fun y => f y * g y) z =
        ((wordSplits word).map fun uv =>
          complexIndependentJet uv.1 f z * complexIndependentJet uv.2 g z).sum :=
    complexIndependentJet_mul_all_explicit word f g U hU hjet hjetg
  have hnear :
      (fun y => complexIndependentJet word (fun z => f z * g z) (input y)) =ᶠ[𝓝 x]
        fun y => ((wordSplits word).map fun uv =>
          complexIndependentJet uv.1 f (input y) *
            complexIndependentJet uv.2 g (input y)).sum := by
    filter_upwards [hinput.continuousAt.tendsto.eventually (hU.mem_nhds hx)] with y hy
    exact hpt (input y) hy
  have hdiff {h : ComplexSpace d → ℂ} (hh : ContDiffOn ℝ (⊤ : ℕ∞) h U)
      (u : List (ComplexDerivativeSlot d)) :
      DifferentiableAt ℝ (fun y => complexIndependentJet u h (input y)) x :=
    (((independentJet_smooth hU hh u).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)).comp x hinput
  unfold ambientSourceDefect
  rw [hnear.fderiv_eq]
  rw [fderiv_sum_mul (wordSplits word)
      (fun uv y => complexIndependentJet uv.1 f (input y))
      (fun uv y => complexIndependentJet uv.2 g (input y)) x vIm
      (fun uv _ => hdiff hf uv.1) (fun uv _ => hdiff hg uv.2),
    fderiv_sum_mul (wordSplits word)
      (fun uv y => complexIndependentJet uv.1 f (input y))
      (fun uv y => complexIndependentJet uv.2 g (input y)) x vRe
      (fun uv _ => hdiff hf uv.1) (fun uv _ => hdiff hg uv.2)]
  exact list_defect_combine (wordSplits word)
    (fun uv => fderiv ℝ (fun y => complexIndependentJet uv.1 f (input y)) x vIm)
    (fun uv => fderiv ℝ (fun y => complexIndependentJet uv.1 f (input y)) x vRe)
    (fun uv => fderiv ℝ (fun y => complexIndependentJet uv.2 g (input y)) x vIm)
    (fun uv => fderiv ℝ (fun y => complexIndependentJet uv.2 g (input y)) x vRe)
    (fun uv => complexIndependentJet uv.1 f (input x))
    (fun uv => complexIndependentJet uv.2 g (input x))

end Hilbert16.ExponentialMonomial
