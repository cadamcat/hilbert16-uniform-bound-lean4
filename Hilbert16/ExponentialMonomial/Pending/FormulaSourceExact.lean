import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.FormulaSourceExpansion
import Hilbert16.ExponentialMonomial.Pending.AmbientSourceExponential
import Hilbert16.ExponentialMonomial.Pending.AmbientSourceProduct
import Hilbert16.ExponentialMonomial.Pending.FormulaSourceSmooth
import Hilbert16.ExponentialMonomial.Pending.FormulaSourceValues
import Hilbert16.ExponentialMonomial.SourceJetForms
import Hilbert16.PacketCalculus.OutputEstimates
/-! # Exact source linearization of finite packet expressions -/

noncomputable section

namespace Hilbert16.ExponentialMonomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

section SourceExactHelpers

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A jet that is constant along the input has both directional derivatives zero. -/
private theorem ambientSourceDefect_const_value {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (vIm vRe : V) (input : V → ComplexSpace d) (x : V)
    (f : ComplexSpace d → ℂ) (word : List (ComplexDerivativeSlot d)) (c : ℂ)
    (h : ∀ y, complexIndependentJet word f y = c) :
    ambientSourceDefect vIm vRe input x f word = 0 := by
  unfold ambientSourceDefect
  have hcomp : (fun y => complexIndependentJet word f (input y)) = fun _ => c :=
    funext fun y => h (input y)
  rw [hcomp, fderiv_const_apply, zero_apply, zero_apply, mul_zero, sub_zero]

/-- Every nonempty independent jet of a coordinate projection is constant. -/
private theorem coordinate_jet_const {d : ℕ} (i₀ : Fin d)
    (word : List (ComplexDerivativeSlot d)) (nonempty : word ≠ []) :
    ∃ c : ℂ, complexIndependentJet word (fun x : ComplexSpace d => x i₀) = fun _ => c := by
  induction word with
  | nil => exact (nonempty rfl).elim
  | cons slot rest ih =>
    cases rest with
    | nil =>
      let L := (ContinuousLinearMap.proj i₀ : ComplexSpace d →L[ℂ] ℂ).restrictScalars ℝ
      refine ⟨L (Pi.single slot.1 (if slot.2 then Complex.I else 1)), ?_⟩
      funext x
      change fderiv ℝ L x _ = _
      rw [L.fderiv]
    | cons next tail =>
      obtain ⟨c, hc⟩ := ih (by simp)
      refine ⟨0, ?_⟩
      funext x
      change fderiv ℝ (complexIndependentJet (next :: tail)
        (fun x : ComplexSpace d => x i₀)) x _ = 0
      rw [hc, fderiv_const_apply]
      rfl

/-- Source defects add when both factors are smooth on the same open set. -/
private theorem ambientSourceDefect_add {d : ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A B : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hA : ContDiffOn ℝ (⊤ : ℕ∞) A U) (hB : ContDiffOn ℝ (⊤ : ℕ∞) B U)
    (vIm vRe : V) (input : V → ComplexSpace d) (x : V)
    (hx : input x ∈ U) (hinput : DifferentiableAt ℝ input x)
    (word : List (ComplexDerivativeSlot d)) :
    ambientSourceDefect vIm vRe input x (fun y => A y + B y) word =
      ambientSourceDefect vIm vRe input x A word +
        ambientSourceDefect vIm vRe input x B word := by
  have hjetsA := smooth_jets_differentiable A U hU hA
  have hjetsB := smooth_jets_differentiable B U hU hB
  have heq : (fun y => complexIndependentJet word (fun z => A z + B z) (input y)) =ᶠ[nhds x]
      fun y => complexIndependentJet word A (input y) +
        complexIndependentJet word B (input y) := by
    have hmem : input ⁻¹' U ∈ nhds x :=
      hinput.continuousAt.preimage_mem_nhds (hU.mem_nhds hx)
    filter_upwards [hmem] with y hy
    exact complexIndependentJet_add_all word A B U hU hjetsA hjetsB (input y) hy
  have hAdiff : DifferentiableAt ℝ (fun y => complexIndependentJet word A (input y)) x :=
    DifferentiableAt.fun_comp' x (hjetsA word (input x) hx) hinput
  have hBdiff : DifferentiableAt ℝ (fun y => complexIndependentJet word B (input y)) x :=
    DifferentiableAt.fun_comp' x (hjetsB word (input x) hx) hinput
  unfold ambientSourceDefect
  rw [Filter.EventuallyEq.fderiv_eq heq, fderiv_fun_add hAdiff hBdiff]
  simp only [add_apply]
  ring

private theorem mapped_sum_flatMap {α β : Type*} (l : List α) (f : α → List β) (φ : β → ℂ) :
    ((l.flatMap f).map φ).sum = ((l.map fun a => ((f a).map φ).sum).sum) := by
  rw [List.map_flatMap]
  exact list_sum_flatMap l fun a => (f a).map φ

private theorem mapped_sum_append {α : Type*} (l₁ l₂ : List α) (φ : α → ℂ) :
    ((l₁ ++ l₂).map φ).sum = (l₁.map φ).sum + (l₂.map φ).sum := by
  rw [List.map_append, List.sum_append]

/-- The value of one retained source term at the input point. -/
private def sourceTermValue {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (vIm vRe : V) (input : V → ComplexSpace (n + k)) (x : V)
    (q : FormulaSourceTerm C) : ℂ :=
  q.factor.eval v (input x) *
    ambientSourceDefect vIm vRe input x (v q.atom) q.sourceWord

private theorem source_sum_mul_right {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (vIm vRe : V) (input : V → ComplexSpace (n + k)) (x : V)
    (qs : List (FormulaSourceTerm C)) (gjet : PacketFormula C) :
    (((qs.map fun q => { q with factor := PacketFormula.mul q.factor gjet }).map
        (sourceTermValue v vIm vRe input x)).sum) =
      ((qs.map (sourceTermValue v vIm vRe input x)).sum) * gjet.eval v (input x) := by
  classical
  let φ := sourceTermValue v vIm vRe input x
  let upd : FormulaSourceTerm C → FormulaSourceTerm C :=
    fun q => { q with factor := PacketFormula.mul q.factor gjet }
  change ((qs.map upd).map φ).sum = (qs.map φ).sum * gjet.eval v (input x)
  rw [List.map_map]
  have hpoint : ∀ q ∈ qs, (φ ∘ upd) q = φ q * gjet.eval v (input x) := by
    intro q _
    simp only [Function.comp_def, φ, upd, sourceTermValue, PacketFormula.eval]
    ring
  rw [list_sum_congr qs (φ ∘ upd) (fun q => φ q * gjet.eval v (input x)) hpoint]
  exact (list_sum_map_mul_right qs φ (gjet.eval v (input x))).symm

private theorem source_sum_mul_left {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (vIm vRe : V) (input : V → ComplexSpace (n + k)) (x : V)
    (qs : List (FormulaSourceTerm C)) (fjet : PacketFormula C) :
    (((qs.map fun q => { q with factor := PacketFormula.mul fjet q.factor }).map
        (sourceTermValue v vIm vRe input x)).sum) =
      fjet.eval v (input x) * ((qs.map (sourceTermValue v vIm vRe input x)).sum) := by
  classical
  let φ := sourceTermValue v vIm vRe input x
  let upd : FormulaSourceTerm C → FormulaSourceTerm C :=
    fun q => { q with factor := PacketFormula.mul fjet q.factor }
  change ((qs.map upd).map φ).sum = fjet.eval v (input x) * (qs.map φ).sum
  rw [List.map_map]
  have hpoint : ∀ q ∈ qs, (φ ∘ upd) q = fjet.eval v (input x) * φ q := by
    intro q _
    simp only [Function.comp_def, φ, upd, sourceTermValue, PacketFormula.eval]
    ring
  rw [list_sum_congr qs (φ ∘ upd) (fun q => fjet.eval v (input x) * φ q) hpoint]
  exact list_sum_map_mul_left qs (fjet.eval v (input x)) φ

private theorem formulaSourceExact_core {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    (vIm vRe : V) (input : V → ComplexSpace (n + k)) (x : V)
    (hx : input x ∈ U) (hinput : DifferentiableAt ℝ input x)
    (hcoordinates : ∀ i : Fin (n + k),
      ambientSourceDefect vIm vRe input x (fun y => y i) [] = 0)
    (f : PacketFormula C) :
    formulaSourceAdmissible f →
    (∀ a ∈ f.atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v a) U) →
    ∀ word : List (ComplexDerivativeSlot (n + k)),
      ambientSourceDefect vIm vRe input x (f.eval v) word =
        ((formulaSourceExpansion f word).map
          (sourceTermValue v vIm vRe input x)).sum := by
  induction f with
  | constant c =>
    intro _ _ word
    cases word with
    | nil =>
      rw [ambientSourceDefect_const_value vIm vRe input x ((PacketFormula.constant c).eval v)
        [] c (fun _ => rfl)]
      simp [formulaSourceExpansion]
    | cons slot rest =>
      rw [ambientSourceDefect_const_value vIm vRe input x ((PacketFormula.constant c).eval v)
        (slot :: rest) 0 (fun y => by
          simp only [PacketFormula.eval]
          exact complexIndependentJet_const (slot :: rest) c y (by simp))]
      simp [formulaSourceExpansion]
  | coordinate i =>
    intro _ _ word
    cases word with
    | nil =>
      simpa [formulaSourceExpansion, PacketFormula.eval] using hcoordinates i
    | cons slot rest =>
      obtain ⟨c, hc⟩ := coordinate_jet_const i (slot :: rest) (by simp)
      rw [show (PacketFormula.coordinate i).eval v = fun z => z i from rfl]
      rw [ambientSourceDefect_const_value vIm vRe input x (fun z => z i) (slot :: rest) c
        (fun y => congrFun hc y)]
      simp [formulaSourceExpansion]
  | atom a =>
    intro _ _ _
    simp [formulaSourceExpansion, sourceTermValue, PacketFormula.eval, one_mul]
  | add f g ihf ihg =>
    intro hf hvalues word
    have hvaluesf : ∀ a ∈ f.atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v a) U :=
      fun a ha => hvalues a (List.mem_append_left g.atoms ha)
    have hvaluesg : ∀ a ∈ g.atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v a) U :=
      fun a ha => hvalues a (List.mem_append_right f.atoms ha)
    have hsf := formulaSourceSmooth f v hf.1 hvaluesf
    have hsg := formulaSourceSmooth g v hf.2 hvaluesg
    have heval : (PacketFormula.add f g).eval v = fun y => f.eval v y + g.eval v y := rfl
    rw [heval, ambientSourceDefect_add hU hsf hsg vIm vRe input x hx hinput word,
      ihf hf.1 hvaluesf word, ihg hf.2 hvaluesg word]
    simp only [formulaSourceExpansion, List.map_append, List.sum_append]
  | mul f g ihf ihg =>
    intro hf hvalues word
    have hvaluesf : ∀ a ∈ f.atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v a) U :=
      fun a ha => hvalues a (List.mem_append_left g.atoms ha)
    have hvaluesg : ∀ a ∈ g.atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v a) U :=
      fun a ha => hvalues a (List.mem_append_right f.atoms ha)
    have hsf := formulaSourceSmooth f v hf.1 hvaluesf
    have hsg := formulaSourceSmooth g v hf.2 hvaluesg
    have heval : (PacketFormula.mul f g).eval v =
        fun y => f.eval v y * g.eval v y := rfl
    rw [heval, ambientSourceDefect_mul hU hsf hsg vIm vRe input x hx hinput word]
    simp only [formulaSourceExpansion]
    rw [mapped_sum_flatMap]
    refine list_sum_congr (wordSplits word) _ _ ?_
    intro uv _
    rw [mapped_sum_append,
      source_sum_mul_right v vIm vRe input x (formulaSourceExpansion f uv.1)
        (formulaJetWord g uv.2),
      source_sum_mul_left v vIm vRe input x (formulaSourceExpansion g uv.2)
        (formulaJetWord f uv.1),
      ihf hf.1 hvaluesf uv.1, ihg hf.2 hvaluesg uv.2,
      congrFun ((formulaSourceValues g v).1 uv.2) (input x),
      congrFun ((formulaSourceValues f v).1 uv.1) (input x)]
  | exp f ih =>
    intro hf hvalues word
    have hsf := formulaSourceSmooth f v hf hvalues
    have heval : (PacketFormula.exp f).eval v = fun y => Complex.exp (f.eval v y) := rfl
    rw [heval, ambientSourceDefect_exp hU hsf vIm vRe input x hx hinput word]
    simp only [formulaSourceExpansion]
    rw [mapped_sum_flatMap]
    refine list_sum_congr (exponentialSourceForm word) _ _ ?_
    intro p _
    rw [source_sum_mul_left v vIm vRe input x (formulaSourceExpansion f p.sourceWord)
        (exponentialSourceFactorFormula p f),
      ih hf hvalues p.sourceWord,
      (formulaSourceValues f v).2 p (input x)]
  | inv _ =>
    intro hf _ _
    simp [formulaSourceAdmissible] at hf
  | differentiate _ _ =>
    intro hf _ _
    simp [formulaSourceAdmissible] at hf

end SourceExactHelpers

/-- Induct on the admissible formula, retaining all computed list terms.
The sum case is directional linearity; product and exponential cases use the
exact source rules and recursive identities at their source words. Symbolic
jet coefficients have the original values by formulaSourceValues. Coordinate
sources vanish by the supplied input's Cauchy-Riemann identity (higher jets
of a coordinate are constant). This covers both independent and path inputs.
Source: 04-calculus.tex:356–367,407–452. -/
theorem formulaSourceExact {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : PacketFormula C) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    (hf : formulaSourceAdmissible f)
    (hvalues : ∀ a ∈ f.atoms, ContDiffOn ℝ (⊤ : ℕ∞) (v a) U)
    (vIm vRe : V) (input : V → ComplexSpace (n + k)) (x : V)
    (hx : input x ∈ U) (hinput : DifferentiableAt ℝ input x)
    (hcoordinates : ∀ i : Fin (n + k),
      ambientSourceDefect vIm vRe input x (fun y => y i) [] = 0)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ambientSourceDefect vIm vRe input x (f.eval v) word =
      ((formulaSourceExpansion f word).map fun q =>
        q.factor.eval v (input x) * ambientSourceDefect vIm vRe input x (v q.atom) q.sourceWord).sum := by
  have hcore :=
    formulaSourceExact_core v hU vIm vRe input x hx hinput hcoordinates f hf hvalues word
  rw [hcore]
  apply congrArg List.sum
  apply congrArg (fun φ => (formulaSourceExpansion f word).map φ)
  funext q
  unfold sourceTermValue
  rfl

end Hilbert16.ExponentialMonomial
