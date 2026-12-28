import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.PolyGrowth
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Leibniz factors for polynomial raw defects

The expansion uses actual evaluations of the input raws on one band.
Source: 04-calculus.tex:305–310,433–442.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.ExponentialMonomial Set Filter
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

private theorem rawProductIndependentExpansion {d : ℕ}
    (J₁ J₂ : List (ComplexDerivativeSlot d) → ℂ)
    (w : List (ComplexDerivativeSlot d)) (a : Fin d) :
    ((wordSplits ((a, true) :: w)).map fun q => J₁ q.1 * J₂ q.2).sum -
      Complex.I * ((wordSplits ((a, false) :: w)).map fun q => J₁ q.1 * J₂ q.2).sum =
    ((wordSplits w).map fun q =>
      J₁ q.1 * (J₂ ((a, true) :: q.2) - Complex.I * J₂ ((a, false) :: q.2)) +
      (J₁ ((a, true) :: q.1) - Complex.I * J₁ ((a, false) :: q.1)) * J₂ q.2).sum := by
  simp only [wordSplits, List.map_append, List.sum_append, List.map_map, Function.comp_def]
  generalize wordSplits w = l
  induction l with
  | nil => simp
  | cons q l ih =>
    simp only [List.map_cons, List.sum_cons]
    linear_combination ih

private theorem rawPathDefect_list {α : Type*} (l : List α) (f : α → ℂ → ℂ) (z : ℂ)
    (hf : ∀ a ∈ l, DifferentiableAt ℝ (f a) z) :
    DifferentiableAt ℝ (fun y => (l.map fun a => f a y).sum) z ∧
    (fderiv ℝ (fun y => (l.map fun a => f a y).sum) z Complex.I -
      Complex.I * fderiv ℝ (fun y => (l.map fun a => f a y).sum) z 1) =
      (l.map fun a => fderiv ℝ (f a) z Complex.I - Complex.I * fderiv ℝ (f a) z 1).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ht, ih⟩ := ih (fun a ha => hf a (List.mem_cons_of_mem _ ha))
    have ha := hf a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]
    refine ⟨ha.add ht, ?_⟩
    have hfd : fderiv ℝ (fun y => f a y + (l.map fun a => f a y).sum) z =
        fderiv ℝ (f a) z + fderiv ℝ (fun y => (l.map fun a => f a y).sum) z :=
      fderiv_add ha ht
    rw [hfd]
    simp only [add_apply]
    linear_combination ih

private theorem rawJetDifferentiable {W : PacketRequest m n k b}
    (T : PacketTest F n b W) (sign : Bool) (j : Fin m)
    {region : Set ℂ} (opened : IsOpen region)
    {g : LiftedFunction Tag (n + k)}
    (V : LiftedEvaluation g region T.input)
    (z : ℂ) (hz : z ∈ region) (inside : z ∈ (T.geometry.room sign j).domain)
    (w : List (ComplexDerivativeSlot (n + k))) : DifferentiableAt ℝ (V.jet w) z := by
  have ho := (T.ordinary.holomorphic z (T.room_ordinary_range inside).1).differentiableAt.restrictScalars ℝ
  have hf := (T.path.freeLog_analytic z (T.geometry.path_domain sign j inside)).differentiableAt.restrictScalars ℝ
  have hinput : DifferentiableAt ℝ T.input z := by
    rw [differentiableAt_pi] at ho hf ⊢
    intro idx
    refine Fin.addCases (fun i => ?_) (fun i => ?_) idx
    · simpa only [PacketTest.input, Fin.append_left] using ho i
    · have hexp : DifferentiableAt ℝ Complex.exp (T.path.freeLog z i) :=
        analyticAt_cexp.differentiableAt.restrictScalars ℝ
      simpa only [PacketTest.input, Fin.append_right, Function.comp_def] using hexp.comp z (hf i)
  obtain ⟨U, r, hU, hzU, _, hrep⟩ := V.locally_represented z hz
  have heq : V.jet w =ᶠ[𝓝 z] (fun y => complexIndependentJet w (g.value r) (T.input y)) := by
    filter_upwards [(hU.inter opened).mem_nhds ⟨hzU, hz⟩]
      with y hy using (hrep y hy).2 w
  exact ((smooth_jets_differentiable (g.value r) (g.domain r) (g.domain_open r)
    (g.smooth r) w (T.input z) (hrep z ⟨hzU, hz⟩).1).comp z hinput).congr_of_eventuallyEq heq

private theorem rawProductDefectExpansion
    {A B : RawCoefficientFamily Tag m n k b} (sign : Bool) (j : Fin m) (μ : Space j.val)
    {W : PacketRequest m n k b} (T : PacketTest F n b W) (L : Tag)
    {region : Set ℂ} (opened : IsOpen region)
    (left : ∀ q : RawProductIndex A B sign j.castSucc μ,
      LiftedEvaluation (A.raw sign ⟨j.castSucc, q.val.1⟩) region T.input)
    (right : ∀ q : RawProductIndex A B sign j.castSucc μ,
      LiftedEvaluation (B.raw sign ⟨j.castSucc, q.val.2⟩) region T.input)
    (hl : ∀ q, (left q).lift = L) (hr : ∀ q, (right q).lift = L)
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k))
    (z : ℂ) (hz : z ∈ region) (inside : z ∈ (T.geometry.room sign j).domain) :
    liftedDefect (rawProductEvaluation A B sign j.castSucc μ
      region T.input L left right hl hr) w dir z =
    ∑ q : RawProductIndex A B sign j.castSucc μ, ((wordSplits w).map fun uv =>
      (left q).jet uv.1 z * liftedDefect (right q) uv.2 dir z +
        liftedDefect (left q) uv.1 dir z * (right q).jet uv.2 z).sum := by
  classical
  let V := rawProductEvaluation A B sign j.castSucc μ
    region T.input L left right hl hr
  have hjet := rawProductEvaluation_jet_eq (A := A) (B := B) sign j.castSucc μ
    region T.input L left right hl hr
  cases dir with
  | independent a =>
    change V.jet ((a, true) :: w) z - Complex.I * V.jet ((a, false) :: w) z = _
    rw [hjet _ z hz, hjet _ z hz, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => rawProductIndependentExpansion
      (fun u => (left q).jet u z) (fun u => (right q).jet u z) w a
  | path =>
    let l := ((Finset.univ : Finset (RawProductIndex A B sign j.castSucc μ)).toList).flatMap
      fun q => (wordSplits w).map fun uv => (q, uv)
    let f := fun a : RawProductIndex A B sign j.castSucc μ ×
        (List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k))) =>
      fun y => (left a.1).jet a.2.1 y * (right a.1).jet a.2.2 y
    have hf : ∀ a ∈ l, DifferentiableAt ℝ (f a) z := fun a _ =>
      (rawJetDifferentiable T sign j opened (left a.1) z hz inside a.2.1).mul
        (rawJetDifferentiable T sign j opened (right a.1) z hz inside a.2.2)
    have heq : V.jet w =ᶠ[𝓝 z] (fun y => (l.map fun a => f a y).sum) := by
      filter_upwards [opened.mem_nhds hz] with y hy
      rw [hjet _ y hy]
      simp [l, f, List.map_flatMap, list_sum_flatMap, List.map_map, Finset.sum_map_toList, Function.comp_def]
    change fderiv ℝ (V.jet w) z Complex.I - Complex.I * fderiv ℝ (V.jet w) z 1 = _
    rw [heq.fderiv_eq, (rawPathDefect_list l f z hf).2]
    have hmul : ∀ a ∈ l,
        fderiv ℝ (f a) z Complex.I - Complex.I * fderiv ℝ (f a) z 1 =
        (left a.1).jet a.2.1 z * liftedDefect (right a.1) a.2.2 .path z +
        liftedDefect (left a.1) a.2.1 .path z * (right a.1).jet a.2.2 z := by
      intro a _
      have hfd : fderiv ℝ (f a) z =
          (left a.1).jet a.2.1 z • fderiv ℝ ((right a.1).jet a.2.2) z +
          (right a.1).jet a.2.2 z • fderiv ℝ ((left a.1).jet a.2.1) z :=
        fderiv_mul (rawJetDifferentiable T sign j opened (left a.1) z hz inside a.2.1)
          (rawJetDifferentiable T sign j opened (right a.1) z hz inside a.2.2)
      simp only [hfd, liftedDefect, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [list_sum_congr l _ _ hmul]
    simp [l, List.map_flatMap, list_sum_flatMap, List.map_map, Finset.sum_map_toList, Function.comp_def]

theorem rawModulusThreshold {Q : PacketRequest m n k b} {ι : Type}
    (A_base : ControlledPacketTests F b Q ι) (ν : VanishingModulus)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H : RateThreshold m,
      (∀ e ∈ H.comparisons, ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1) ∧
      ∀ i sign j z, z ∈ ((A_base.test i).geometry.room sign j).domain →
        H.Ready (A_base.test i).path z.re → ν.value z.re ≤ ε := by
  obtain ⟨U, hU⟩ := eventually_atTop.mp
    (ν.tends_zero.eventually (gt_mem_nhds hε))
  let H : RateThreshold m :=
    ⟨(List.finRange m).map fun j => (RateExpression.logarithm j, Real.exp U)⟩
  refine ⟨H, ?_, ?_⟩
  · intro e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp he
    obtain ⟨t, ht, hte⟩ := A_base.logarithm_comparisons j
    exact ⟨t, ht, hte.symm⟩
  · intro i sign j z hz hr
    have hstart : (A_base.test i).path.start < z.re := by
      have h := hz.1
      rw [(A_base.test i).geometry.common_start] at h
      exact lt_of_le_of_lt (A_base.test i).geometry.path_start h
    have h := hr _ (List.mem_map.mpr
      ⟨(A_base.test i).path.smallestNode, List.mem_finRange _, rfl⟩)
    change Real.exp U ≤ (A_base.test i).path.referenceLog
      (A_base.test i).path.smallestNode z.re at h
    rw [(A_base.test i).path.smallest_log z.re hstart, Real.exp_le_exp] at h
    exact (hU z.re h).le

/-- One chain-rule summand: a scalar factor times an input raw defect. -/
structure PolyChainFactor (n k s : ℕ) (d : ℕ) (P : Space d → Prop) where
  coef : ℂ → ℂ
  inputIdx : Fin s
  label : Space d
  subword : List (ComplexDerivativeSlot (n + k))
  memP : P label

variable (A : PacketTuple C s) (sign : Bool) (j : Fin m)
  {W_req : PacketRequest m n k b} (T : PacketTest F n b W_req)
  (L : Tag) (P : Space j.val → Prop) {region : Set ℂ}
  (E_in : ∀ (e : Fin s) (β : Space j.val), P β →
    LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩)
      region T.input)
  (hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L)

def chainValue (t : PolyChainFactor n k s j.val P)
    (direction : DefectDirection (n + k)) (z : ℂ) : ℂ :=
  t.coef z * liftedDefect (E_in t.inputIdx t.label t.memP) t.subword direction z

private def chainScaleLeft (a : ℂ → ℂ) (terms : List (PolyChainFactor n k s j.val P)) :
    List (PolyChainFactor n k s j.val P) :=
  terms.map fun t => { t with coef := fun y => a y * t.coef y }

private def chainScaleRight (terms : List (PolyChainFactor n k s j.val P)) (b : ℂ → ℂ) :
    List (PolyChainFactor n k s j.val P) :=
  terms.map fun t => { t with coef := fun y => t.coef y * b y }

private theorem chainScaleLeft_sum (a : ℂ → ℂ) (terms : List (PolyChainFactor n k s j.val P))
    (direction : DefectDirection (n + k)) (z : ℂ) :
    ((chainScaleLeft j P a terms).map fun t => chainValue A sign j T P E_in t direction z).sum =
      a z * ((terms.map fun t => chainValue A sign j T P E_in t direction z).sum) := by
  simp only [chainScaleLeft, chainValue, List.map_map, Function.comp_def]
  have h := list_sum_congr terms
      (fun t => (a z * t.coef z) * liftedDefect (E_in t.inputIdx t.label t.memP)
        t.subword direction z)
      (fun t => a z * (t.coef z * liftedDefect (E_in t.inputIdx t.label t.memP)
        t.subword direction z))
      fun _ _ => mul_assoc _ _ _
  rw [h, list_sum_map_mul_left]

private theorem chainScaleRight_sum (terms : List (PolyChainFactor n k s j.val P)) (b : ℂ → ℂ)
    (direction : DefectDirection (n + k)) (z : ℂ) :
    ((chainScaleRight j P terms b).map fun t => chainValue A sign j T P E_in t direction z).sum =
      ((terms.map fun t => chainValue A sign j T P E_in t direction z).sum) * b z := by
  simp only [chainScaleRight, chainValue, List.map_map, Function.comp_def]
  have h := list_sum_congr terms
      (fun t => (t.coef z * b z) * liftedDefect (E_in t.inputIdx t.label t.memP)
        t.subword direction z)
      (fun t => (t.coef z * liftedDefect (E_in t.inputIdx t.label t.memP)
        t.subword direction z) * b z)
      fun _ _ => by ring
  rw [h]
  exact (list_sum_map_mul_right terms
    (fun t => t.coef z * liftedDefect (E_in t.inputIdx t.label t.memP) t.subword direction z)
    (b z)).symm

/-- Finite Leibniz expansion of a polynomial raw defect into input raw defects.
Source: 04-calculus.tex:305–310,433–442. -/
def polyChainFactors (q : PacketPolynomial s) (π : Space j.val)
    (hπ : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc π, P β)
    (w : List (ComplexDerivativeSlot (n + k))) : List (PolyChainFactor n k s j.val P) :=
  match q with
  | .constant _ => []
  | .input e =>
      [{ coef := fun _ => 1, inputIdx := e, label := π, subword := w,
         memP := hπ π (Finset.mem_singleton_self π) }]
  | .add f g =>
      polyChainFactors f π (fun β hβ => hπ β (Finset.mem_union_left _ hβ)) w ++
        polyChainFactors g π (fun β hβ => hπ β (Finset.mem_union_right _ hβ)) w
  | .mul f g =>
      let D := region
      let left := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
          sign j.castSucc π =>
        polyRawScopedEval A sign j.castSucc T D L P E_in hL f fib.val.1
          (fun β hβ => hπ β (Finset.mem_biUnion.mpr
            ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))
      let right := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
          sign j.castSucc π =>
        polyRawScopedEval A sign j.castSucc T D L P E_in hL g fib.val.2
          (fun β hβ => hπ β (Finset.mem_biUnion.mpr
            ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))
      ((Finset.univ : Finset (RawProductIndex (polyRawFamily A f)
          (polyRawFamily A g) sign j.castSucc π)).toList).flatMap fun fib =>
        (wordSplits w).flatMap fun uv =>
          chainScaleLeft j P (fun y => (left fib).1.jet uv.1 y)
              (polyChainFactors g fib.val.2
                (fun β hβ => hπ β (Finset.mem_biUnion.mpr
                  ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩)) uv.2) ++
            chainScaleRight j P
              (polyChainFactors f fib.val.1
                (fun β hβ => hπ β (Finset.mem_biUnion.mpr
                  ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩)) uv.1)
              (fun y => (right fib).1.jet uv.2 y)

/-- The product rule holds on the actual open domain of the finitely
many operands. The room supplies differentiability of the input.
Source: 04-calculus.tex:95–109,245–313,433–442. -/
theorem polyChainFactors_exact
    (opened : IsOpen region)
    (direction : DefectDirection (n + k)) (z : ℂ)
    (hz : z ∈ region) (inside : z ∈ (T.geometry.room sign j).domain) (q : PacketPolynomial s) :
    ∀ (π : Space j.val)
      (hπ : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc π, P β)
      (w : List (ComplexDerivativeSlot (n + k))),
      liftedDefect (polyRawScopedEval A sign j.castSucc T
          region L P E_in hL q π hπ).1 w direction z =
        ((polyChainFactors A sign j T L P E_in hL q π hπ w).map
          fun t => chainValue A sign j T P E_in t direction z).sum := by
  let D := region
  induction q with
  | constant c =>
    intro π hπ w
    cases direction with
    | independent a =>
      simp only [polyChainFactors, List.map_nil, List.sum_nil, liftedDefect]
      have h1 : (polyRawScopedEval A sign j.castSucc T region L P E_in hL
          (.constant c) π hπ).1.jet ((a, true) :: w) z = 0 := rfl
      have h2 : (polyRawScopedEval A sign j.castSucc T region L P E_in hL
          (.constant c) π hπ).1.jet ((a, false) :: w) z = 0 := rfl
      simp [h1, h2]
    | path =>
      simp only [polyChainFactors, List.map_nil, List.sum_nil, liftedDefect]
      have hjet : (polyRawScopedEval A sign j.castSucc T
          region L P E_in hL (.constant c) π hπ).1.jet w =
          fun _ => (if w = [] then (if π = 0 then c else 0) else 0) := rfl
      rw [hjet]
      simp [zero_apply]
  | input e =>
    intro π hπ w
    simp only [polyChainFactors, List.map_singleton, List.sum_singleton, chainValue, one_mul]
    have hjet : (polyRawScopedEval A sign j.castSucc T
        region L P E_in hL (.input e) π hπ).1.jet =
        (E_in e π (hπ π (Finset.mem_singleton_self π))).jet := rfl
    simp only [liftedDefect]
    rw [hjet]
  | add f g ihf ihg =>
    intro π hπ w
    let Rf := polyRawScopedEval A sign j.castSucc T D L P E_in hL f π
      (fun β hβ => hπ β (Finset.mem_union_left _ hβ))
    let Rg := polyRawScopedEval A sign j.castSucc T D L P E_in hL g π
      (fun β hβ => hπ β (Finset.mem_union_right _ hβ))
    have hf := ihf π (fun β hβ => hπ β (Finset.mem_union_left _ hβ)) w
    have hg := ihg π (fun β hβ => hπ β (Finset.mem_union_right _ hβ)) w
    simp only [polyChainFactors, List.map_append, List.sum_append]
    cases direction with
    | independent a =>
      change (Rf.1.jet ((a, true) :: w) z + Rg.1.jet ((a, true) :: w) z) -
          Complex.I * (Rf.1.jet ((a, false) :: w) z + Rg.1.jet ((a, false) :: w) z) = _
      change Rf.1.jet ((a, true) :: w) z - Complex.I * Rf.1.jet ((a, false) :: w) z = _ at hf
      change Rg.1.jet ((a, true) :: w) z - Complex.I * Rg.1.jet ((a, false) :: w) z = _ at hg
      linear_combination hf + hg
    | path =>
      change fderiv ℝ (Rf.1.jet w + Rg.1.jet w) z Complex.I -
          Complex.I * fderiv ℝ (Rf.1.jet w + Rg.1.jet w) z 1 = _
      change fderiv ℝ (Rf.1.jet w) z Complex.I - Complex.I * fderiv ℝ (Rf.1.jet w) z 1 = _ at hf
      change fderiv ℝ (Rg.1.jet w) z Complex.I - Complex.I * fderiv ℝ (Rg.1.jet w) z 1 = _ at hg
      have hdf := rawJetDifferentiable T sign j opened Rf.1 z hz inside w
      have hdg := rawJetDifferentiable T sign j opened Rg.1 z hz inside w
      rw [fderiv_add hdf hdg]
      simp only [add_apply]
      linear_combination hf + hg
  | mul f g ihf ihg =>
    intro π hπ w
    classical
    let left := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
        sign j.castSucc π =>
      polyRawScopedEval A sign j.castSucc T D L P E_in hL f fib.val.1
        (fun β hβ => hπ β (Finset.mem_biUnion.mpr
          ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))
    let right := fun fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g)
        sign j.castSucc π =>
      polyRawScopedEval A sign j.castSucc T D L P E_in hL g fib.val.2
        (fun β hβ => hπ β (Finset.mem_biUnion.mpr
          ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))
    have hprod := rawProductDefectExpansion (A := polyRawFamily A f) (B := polyRawFamily A g)
      sign j π T L opened (fun fib => (left fib).1) (fun fib => (right fib).1)
      (fun fib => (left fib).2) (fun fib => (right fib).2) w direction z hz inside
    have hsplit : ∀ fib
        (uv : List (ComplexDerivativeSlot (n + k)) × List (ComplexDerivativeSlot (n + k))),
        (left fib).1.jet uv.1 z * liftedDefect (right fib).1 uv.2 direction z +
          liftedDefect (left fib).1 uv.1 direction z * (right fib).1.jet uv.2 z =
        ((chainScaleLeft j P (fun y => (left fib).1.jet uv.1 y)
            (polyChainFactors A sign j T L P E_in hL g fib.val.2
              (fun β hβ => hπ β (Finset.mem_biUnion.mpr
                ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩)) uv.2) ++
          chainScaleRight j P
            (polyChainFactors A sign j T L P E_in hL f fib.val.1
              (fun β hβ => hπ β (Finset.mem_biUnion.mpr
                ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩)) uv.1)
            (fun y => (right fib).1.jet uv.2 y)).map
          fun t => chainValue A sign j T P E_in t direction z).sum := by
      intro fib uv
      have hg := ihg fib.val.2
        (fun β hβ => hπ β (Finset.mem_biUnion.mpr
          ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩)) uv.2
      have hf := ihf fib.val.1
        (fun β hβ => hπ β (Finset.mem_biUnion.mpr
          ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩)) uv.1
      rw [hg, hf, ← chainScaleLeft_sum, ← chainScaleRight_sum, List.map_append, List.sum_append]
    have hword : ∀ fib, ((wordSplits w).map fun uv =>
        (left fib).1.jet uv.1 z * liftedDefect (right fib).1 uv.2 direction z +
          liftedDefect (left fib).1 uv.1 direction z * (right fib).1.jet uv.2 z).sum =
        (((wordSplits w).flatMap fun uv =>
          chainScaleLeft j P (fun y => (left fib).1.jet uv.1 y)
              (polyChainFactors A sign j T L P E_in hL g fib.val.2
                (fun β hβ => hπ β (Finset.mem_biUnion.mpr
                  ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩)) uv.2) ++
            chainScaleRight j P
              (polyChainFactors A sign j T L P E_in hL f fib.val.1
                (fun β hβ => hπ β (Finset.mem_biUnion.mpr
                  ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩)) uv.1)
              (fun y => (right fib).1.jet uv.2 y)).map
          fun t => chainValue A sign j T P E_in t direction z).sum := by
      intro fib
      rw [List.map_flatMap, list_sum_flatMap]
      refine list_sum_congr (wordSplits w) _ _ fun uv _ => hsplit fib uv
    have hrec : (polyRawScopedEval A sign j.castSucc T D L P E_in hL (.mul f g) π hπ).1 =
        rawProductEvaluation (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc π D T.input L
          (fun fib => (left fib).1) (fun fib => (right fib).1)
          (fun fib => (left fib).2) (fun fib => (right fib).2) := rfl
    rw [hrec]
    refine Eq.trans hprod ?_
    unfold polyChainFactors
    rw [List.map_flatMap, list_sum_flatMap, Finset.sum_map_toList]
    refine Finset.sum_congr rfl fun fib _ => hword fib

theorem polyChainFactors_provenance (q : PacketPolynomial s) :
    ∀ (π : Space j.val)
      (hπ : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc π, P β)
      (w : List (ComplexDerivativeSlot (n + k)))
      (t : PolyChainFactor n k s j.val P),
      t ∈ polyChainFactors A sign j T L P E_in hL q π hπ w →
        q.UsesInput t.inputIdx ∧ t.subword.Sublist w ∧
          t.label ∈ polyRawSourcePrefixes A sign q j.castSucc π := by
  induction q with
  | constant _ =>
    intro π hπ w t ht
    simp [polyChainFactors] at ht
  | input e =>
    intro π hπ w t ht
    simp only [polyChainFactors, List.mem_singleton] at ht
    subst ht
    exact ⟨rfl, List.Sublist.refl _, Finset.mem_singleton_self _⟩
  | add f g ihf ihg =>
    intro π hπ w t ht
    simp only [polyChainFactors, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨hu, hs, hl⟩ := ihf π (fun β hβ => hπ β (Finset.mem_union_left _ hβ)) w t ht
      exact ⟨Or.inl hu, hs, Finset.mem_union_left _ hl⟩
    · obtain ⟨hu, hs, hl⟩ := ihg π (fun β hβ => hπ β (Finset.mem_union_right _ hβ)) w t ht
      exact ⟨Or.inr hu, hs, Finset.mem_union_right _ hl⟩
  | mul f g ihf ihg =>
    intro π hπ w t ht
    classical
    simp only [polyChainFactors, List.mem_flatMap] at ht
    obtain ⟨fib, _, ht⟩ := ht
    obtain ⟨uv, huv, ht⟩ := ht
    simp only [List.mem_append] at ht
    rcases ht with ht | ht
    · simp only [chainScaleLeft, List.mem_map] at ht
      obtain ⟨t0, ht0, rfl⟩ := ht
      obtain ⟨hu, hs, hl⟩ := ihg fib.val.2
        (fun β hβ => hπ β (Finset.mem_biUnion.mpr
          ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩)) uv.2 t0 ht0
      exact ⟨Or.inr hu, hs.trans (wordSplits_sublist w uv huv).2,
        Finset.mem_biUnion.mpr ⟨fib.val, fib.property, Finset.mem_union_right _ hl⟩⟩
    · simp only [chainScaleRight, List.mem_map] at ht
      obtain ⟨t0, ht0, rfl⟩ := ht
      obtain ⟨hu, hs, hl⟩ := ihf fib.val.1
        (fun β hβ => hπ β (Finset.mem_biUnion.mpr
          ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩)) uv.1 t0 ht0
      exact ⟨Or.inl hu, hs.trans (wordSplits_sublist w uv huv).1,
        Finset.mem_biUnion.mpr ⟨fib.val, fib.property, Finset.mem_union_left _ hl⟩⟩

def polyChainCount (Nf Ns : ℕ) : PacketPolynomial s → ℕ
  | .constant _ => 0
  | .input _ => 1
  | .add f g => polyChainCount Nf Ns f + polyChainCount Nf Ns g
  | .mul f g => Nf * (Ns * (polyChainCount Nf Ns g + polyChainCount Nf Ns f))

private theorem list_length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (M : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ M) : (l.flatMap f).length ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := h a List.mem_cons_self
    have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    calc (f a).length + (l.flatMap f).length
        ≤ M + l.length * M := add_le_add ha hl
      _ = (l.length + 1) * M := by ring

theorem polyChainFactors_length_le (Nf K : ℕ) (q : PacketPolynomial s) :
    ∀ (π : Space j.val)
      (hπ : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc π, P β),
      polyMaxFiberCard A sign q j.castSucc π ≤ Nf →
      ∀ (w : List (ComplexDerivativeSlot (n + k))),
      w.length ≤ K →
      (polyChainFactors A sign j T L P E_in hL q π hπ w).length ≤
        polyChainCount Nf (2 ^ K) q := by
  induction q with
  | constant _ =>
    intro π hπ _ w _
    simp [polyChainFactors, polyChainCount]
  | input _ =>
    intro π hπ _ w _
    simp [polyChainFactors, polyChainCount]
  | add f g ihf ihg =>
    intro π hπ hNf w hw
    simp only [polyChainFactors, polyChainCount, List.length_append]
    exact add_le_add
      (ihf π (fun β hβ => hπ β (Finset.mem_union_left _ hβ))
        ((le_max_left _ _).trans hNf) w hw)
      (ihg π (fun β hβ => hπ β (Finset.mem_union_right _ hβ))
        ((le_max_right _ _).trans hNf) w hw)
  | mul f g ihf ihg =>
    intro π hπ hNf w hw
    classical
    unfold polyChainFactors polyChainCount
    let S_fib := rawProductFiberFinset (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc π
    have hfib_f : ∀ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc π,
        polyMaxFiberCard A sign f j.castSucc fib.val.1 ≤ Nf := fun fib =>
      ((le_max_left _ _).trans (Finset.le_sup
        (f := fun fib' : Space j.val × Space j.val =>
          max (polyMaxFiberCard A sign f j.castSucc fib'.1)
            (polyMaxFiberCard A sign g j.castSucc fib'.2))
        fib.property)).trans ((le_max_right _ _).trans hNf)
    have hfib_g : ∀ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc π,
        polyMaxFiberCard A sign g j.castSucc fib.val.2 ≤ Nf := fun fib =>
      ((le_max_right _ _).trans (Finset.le_sup
        (f := fun fib' : Space j.val × Space j.val =>
          max (polyMaxFiberCard A sign f j.castSucc fib'.1)
            (polyMaxFiberCard A sign g j.castSucc fib'.2))
        fib.property)).trans ((le_max_right _ _).trans hNf)
    refine (list_length_flatMap_le _ _
      (2 ^ K * (polyChainCount Nf (2 ^ K) g + polyChainCount Nf (2 ^ K) f))
      (fun fib _ => ?_)).trans (Nat.mul_le_mul_right _ ?_)
    · refine (list_length_flatMap_le (wordSplits w) _
        (polyChainCount Nf (2 ^ K) g + polyChainCount Nf (2 ^ K) f)
        (fun uv huv => ?_)).trans (Nat.mul_le_mul_right _ ?_)
      · have hlen := wordSplits_length w uv huv
        have huv1 : uv.1.length ≤ K := by omega
        have huv2 : uv.2.length ≤ K := by omega
        rw [List.length_append, chainScaleLeft, chainScaleRight, List.length_map, List.length_map]
        exact add_le_add
          (ihg fib.val.2
            (fun β hβ => hπ β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩))
            (hfib_g fib) uv.2 huv2)
          (ihf fib.val.1
            (fun β hβ => hπ β (Finset.mem_biUnion.mpr
              ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩))
            (hfib_f fib) uv.1 huv1)
      · rw [wordSplits_card]
        exact Nat.pow_le_pow_right two_pos hw
    · rw [Finset.length_toList, Finset.card_univ, Fintype.card_coe]
      exact (le_max_left _ _).trans hNf

def polyCoefCoeff₁ (Nf Ns : ℝ) : PacketPolynomial s → ℝ
  | .constant _ => 0
  | .input _ => 0
  | .add f g => polyCoefCoeff₁ Nf Ns f + polyCoefCoeff₁ Nf Ns g
  | .mul f g =>
      polyRawLogCoeff₁ 1 Nf Ns f + polyRawLogCoeff₁ 1 Nf Ns g +
        polyCoefCoeff₁ Nf Ns f + polyCoefCoeff₁ Nf Ns g

def polyCoefCoeff₀ (Nf Ns : ℝ) : PacketPolynomial s → ℝ
  | .constant _ => 0
  | .input _ => 0
  | .add f g => polyCoefCoeff₀ Nf Ns f + polyCoefCoeff₀ Nf Ns g
  | .mul f g =>
      polyRawLogCoeff₀ 1 0 Nf Ns f + polyRawLogCoeff₀ 1 0 Nf Ns g +
        polyCoefCoeff₀ Nf Ns f + polyCoefCoeff₀ Nf Ns g

theorem polyCoefCoeff₁_nonneg (Nf Ns : ℝ) (hNf : 0 ≤ Nf) (hNs : 0 ≤ Ns)
    (q : PacketPolynomial s) : 0 ≤ polyCoefCoeff₁ Nf Ns q := by
  induction q with
  | constant _ => exact le_rfl
  | input _ => exact le_rfl
  | add f g ihf ihg => exact add_nonneg ihf ihg
  | mul f g ihf ihg =>
    exact add_nonneg (add_nonneg
      (add_nonneg (polyRawLogCoeff₁_nonneg 1 Nf Ns zero_le_one hNf hNs f)
        (polyRawLogCoeff₁_nonneg 1 Nf Ns zero_le_one hNf hNs g)) ihf) ihg

theorem polyCoefCoeff₀_nonneg (Nf Ns : ℝ) (hNf : 0 ≤ Nf) (hNs : 0 ≤ Ns)
    (q : PacketPolynomial s) : 0 ≤ polyCoefCoeff₀ Nf Ns q := by
  induction q with
  | constant _ => exact le_rfl
  | input _ => exact le_rfl
  | add f g ihf ihg => exact add_nonneg ihf ihg
  | mul f g ihf ihg =>
    exact add_nonneg (add_nonneg
      (add_nonneg (polyRawLogCoeff₀_nonneg 1 0 Nf Ns le_rfl hNf hNs f)
        (polyRawLogCoeff₀_nonneg 1 0 Nf Ns le_rfl hNf hNs g)) ihf) ihg

theorem polyChainFactors_coef_logLe
    (Y Nf : ℝ) (K : ℕ) (hY : 0 ≤ Y) (hNf0 : 0 ≤ Nf)
    (z : ℂ) (hz : z ∈ region)
    (W : List (ComplexDerivativeSlot (n + k)))
    (q : PacketPolynomial s)
    (hBin : ∀ (e : Fin s), q.UsesInput e → ∀ (β : Space j.val) (hβ : P β)
      (u : List (ComplexDerivativeSlot (n + k))),
      u.Sublist W → logPlusNorm ((E_in e β hβ).jet u z) ≤ Y) :
    ∀ (π : Space j.val)
      (hπ : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc π, P β),
      (polyMaxFiberCard A sign q j.castSucc π : ℝ) ≤ Nf →
      ∀ (w : List (ComplexDerivativeSlot (n + k))),
      w.Sublist W → w.length ≤ K →
      ∀ t ∈ polyChainFactors A sign j T L P E_in hL q π hπ w,
      logPlusNorm (t.coef z) ≤
        polyCoefCoeff₁ Nf ((2 ^ K : ℕ) : ℝ) q * Y +
          polyCoefCoeff₀ Nf ((2 ^ K : ℕ) : ℝ) q := by
  let Ns : ℝ := ((2 ^ K : ℕ) : ℝ)
  have hNs0 : 0 ≤ Ns := Nat.cast_nonneg _
  induction q with
  | constant _ =>
    intro π hπ _ w _ _ t ht
    simp [polyChainFactors] at ht
  | input _ =>
    intro π hπ _ w _ _ t ht
    simp only [polyChainFactors, List.mem_singleton] at ht
    subst ht
    simp [polyCoefCoeff₁, polyCoefCoeff₀, logPlusNorm]
  | add f g ihf ihg =>
    intro π hπ hNf w hsubW hw t ht
    have hf1 := polyCoefCoeff₁_nonneg Nf Ns hNf0 hNs0 f
    have hg1 := polyCoefCoeff₁_nonneg Nf Ns hNf0 hNs0 g
    have hf0 := polyCoefCoeff₀_nonneg Nf Ns hNf0 hNs0 f
    have hg0 := polyCoefCoeff₀_nonneg Nf Ns hNf0 hNs0 g
    have hfNf : (polyMaxFiberCard A sign f j.castSucc π : ℝ) ≤ Nf :=
      (Nat.cast_le.mpr (le_max_left _ _)).trans hNf
    have hgNf : (polyMaxFiberCard A sign g j.castSucc π : ℝ) ≤ Nf :=
      (Nat.cast_le.mpr (le_max_right _ _)).trans hNf
    simp only [polyChainFactors, List.mem_append, polyCoefCoeff₁, polyCoefCoeff₀] at ht ⊢
    rcases ht with ht | ht
    · have h := ihf (fun e he => hBin e (Or.inl he)) π _ hfNf w hsubW hw t ht
      nlinarith
    · have h := ihg (fun e he => hBin e (Or.inr he)) π _ hgNf w hsubW hw t ht
      nlinarith
  | mul f g ihf ihg =>
    intro π hπ hNf w hsubW hw t ht
    classical
    have hfL1 := polyRawLogCoeff₁_nonneg 1 Nf Ns zero_le_one hNf0 hNs0 f
    have hgL1 := polyRawLogCoeff₁_nonneg 1 Nf Ns zero_le_one hNf0 hNs0 g
    have hfL0 := polyRawLogCoeff₀_nonneg 1 0 Nf Ns le_rfl hNf0 hNs0 f
    have hgL0 := polyRawLogCoeff₀_nonneg 1 0 Nf Ns le_rfl hNf0 hNs0 g
    have hfC1 := polyCoefCoeff₁_nonneg Nf Ns hNf0 hNs0 f
    have hgC1 := polyCoefCoeff₁_nonneg Nf Ns hNf0 hNs0 g
    have hfC0 := polyCoefCoeff₀_nonneg Nf Ns hNf0 hNs0 f
    have hgC0 := polyCoefCoeff₀_nonneg Nf Ns hNf0 hNs0 g
    have hfib_f : ∀ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc π,
        (polyMaxFiberCard A sign f j.castSucc fib.val.1 : ℝ) ≤ Nf := fun fib =>
      (Nat.cast_le.mpr (((le_max_left _ _).trans (Finset.le_sup
        (f := fun fib' : Space j.val × Space j.val =>
          max (polyMaxFiberCard A sign f j.castSucc fib'.1)
            (polyMaxFiberCard A sign g j.castSucc fib'.2))
        fib.property)).trans (le_max_right _ _))).trans hNf
    have hfib_g : ∀ fib : RawProductIndex (polyRawFamily A f) (polyRawFamily A g) sign j.castSucc π,
        (polyMaxFiberCard A sign g j.castSucc fib.val.2 : ℝ) ≤ Nf := fun fib =>
      (Nat.cast_le.mpr (((le_max_right _ _).trans (Finset.le_sup
        (f := fun fib' : Space j.val × Space j.val =>
          max (polyMaxFiberCard A sign f j.castSucc fib'.1)
            (polyMaxFiberCard A sign g j.castSucc fib'.2))
        fib.property)).trans (le_max_right _ _))).trans hNf
    simp only [polyChainFactors, List.mem_flatMap, List.mem_append] at ht
    obtain ⟨fib, _, uv, huv, ht⟩ := ht
    have hπ_f : ∀ β ∈ polyRawSourcePrefixes A sign f j.castSucc fib.val.1, P β :=
      fun β hβ => hπ β (Finset.mem_biUnion.mpr ⟨fib.val, fib.property, Finset.mem_union_left _ hβ⟩)
    have hπ_g : ∀ β ∈ polyRawSourcePrefixes A sign g j.castSucc fib.val.2, P β :=
      fun β hβ => hπ β (Finset.mem_biUnion.mpr ⟨fib.val, fib.property, Finset.mem_union_right _ hβ⟩)
    have hlen := wordSplits_length w uv huv
    have huv1 : uv.1.length ≤ K := by omega
    have huv2 : uv.2.length ≤ K := by omega
    have hsub1 : uv.1.Sublist W := (wordSplits_sublist w uv huv).1.trans hsubW
    have hsub2 : uv.2.Sublist W := (wordSplits_sublist w uv huv).2.trans hsubW
    rcases ht with ht | ht
    · simp only [chainScaleLeft, List.mem_map] at ht
      obtain ⟨t0, ht0, rfl⟩ := ht
      have hjet_f := (polyRawScopedEval_jet_logLe A sign j.castSucc T
        region L P E_in hL Y Nf K hY hNf0 z hz W f
        (fun e he => hBin e (Or.inl he)) fib.val.1 hπ_f (hfib_f fib) uv.1 hsub1 huv1).trans
        (polyRawLogBound_affine Y 1 0 Nf Ns Y hNf0 hNs0 (by linarith) f)
      have hcoef_g := ihg (fun e he => hBin e (Or.inr he)) fib.val.2 hπ_g (hfib_g fib)
        uv.2 hsub2 huv2 t0 ht0
      have hmul := logPlusNorm_mul_le
        ((polyRawScopedEval A sign j.castSucc T region L P E_in hL f
          fib.val.1 hπ_f).1.jet uv.1 z)
        (t0.coef z)
      simp only [polyCoefCoeff₁, polyCoefCoeff₀]
      nlinarith
    · simp only [chainScaleRight, List.mem_map] at ht
      obtain ⟨t0, ht0, rfl⟩ := ht
      have hjet_g := (polyRawScopedEval_jet_logLe A sign j.castSucc T
        region L P E_in hL Y Nf K hY hNf0 z hz W g
        (fun e he => hBin e (Or.inr he)) fib.val.2 hπ_g (hfib_g fib) uv.2 hsub2 huv2).trans
        (polyRawLogBound_affine Y 1 0 Nf Ns Y hNf0 hNs0 (by linarith) g)
      have hcoef_f := ihf (fun e he => hBin e (Or.inl he)) fib.val.1 hπ_f (hfib_f fib)
        uv.1 hsub1 huv1 t0 ht0
      have hmul := logPlusNorm_mul_le (t0.coef z)
        ((polyRawScopedEval A sign j.castSucc T region L P E_in hL g
          fib.val.2 hπ_g).1.jet uv.2 z)
      simp only [polyCoefCoeff₁, polyCoefCoeff₀]
      nlinarith

end Hilbert16.FramePolynomial
