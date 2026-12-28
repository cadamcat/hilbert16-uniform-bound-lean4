import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FamilyThresholdEvents
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PacketSourceCoverage
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Pending.RetainedSourceProduct
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.SourceLossOperations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.DisplayedSources
import Hilbert16.OneRateLayers.Pending.EventuallyForallList
import Hilbert16.PacketCalculus.Arithmetic
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.OutputEstimates
import Hilbert16.PacketCalculus.Pending.PolyInputSideNeed
import Hilbert16.PacketCalculus.Pending.PolySourceListOrigin
import Hilbert16.PacketCalculus.PolyAssembly
import Hilbert16.PacketCalculus.PolyAssemblyBase
import Hilbert16.PacketCalculus.PolyBundledSource
import Hilbert16.PacketCalculus.PolyOccurrenceCoverage
import Hilbert16.PacketCalculus.PolyRawSourceTransport
import Hilbert16.PacketCalculus.PolySourceLists
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.PreparedPolynomialEvaluations
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.SourceRequirements
/-!
# Raw sources of the polynomial raws
-/

noncomputable section

namespace Hilbert16.PacketCalculus

open Hilbert16.Blueprint Hilbert16.ExponentialMonomial Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

section RawProductDefects

open Filter
open scoped Topology BigOperators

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
    {room : Set ℂ} (hopen : IsOpen room) (hroom : room ⊆ (T.geometry.room sign j).domain)
    {g : LiftedFunction Tag (n + k)}
    (V : LiftedEvaluation g room T.input)
    (z : ℂ) (hz : z ∈ room)
    (w : List (ComplexDerivativeSlot (n + k))) : DifferentiableAt ℝ (V.jet w) z := by
  have ho := (T.ordinary.holomorphic z (T.room_ordinary_range (hroom hz)).1).differentiableAt.restrictScalars ℝ
  have hf := (T.path.freeLog_analytic z (T.geometry.path_domain sign j (hroom hz))).differentiableAt.restrictScalars ℝ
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
    filter_upwards [(hU.inter hopen).mem_nhds ⟨hzU, hz⟩]
      with y hy using (hrep y hy).2 w
  exact ((smooth_jets_differentiable (g.value r) (g.domain r) (g.domain_open r)
    (g.smooth r) w (T.input z) (hrep z ⟨hzU, hz⟩).1).comp z hinput).congr_of_eventuallyEq heq

private theorem rawProductDefectExpansion
    {A B : RawCoefficientFamily Tag m n k b} (sign : Bool) (j : Fin m) (μ : Space j.val)
    {W : PacketRequest m n k b} (T : PacketTest F n b W) (L : Tag)
    {room : Set ℂ} (hopen : IsOpen room) (hroom : room ⊆ (T.geometry.room sign j).domain)
    (left : ∀ q : RawProductIndex A B sign j.castSucc μ,
      LiftedEvaluation (A.raw sign ⟨j.castSucc, q.val.1⟩) room T.input)
    (right : ∀ q : RawProductIndex A B sign j.castSucc μ,
      LiftedEvaluation (B.raw sign ⟨j.castSucc, q.val.2⟩) room T.input)
    (hl : ∀ q, (left q).lift = L) (hr : ∀ q, (right q).lift = L)
    (w : List (ComplexDerivativeSlot (n + k))) (dir : DefectDirection (n + k))
    (z : ℂ) (hz : z ∈ room) :
    liftedDefect (rawProductEvaluation A B sign j.castSucc μ
      room T.input L left right hl hr) w dir z =
    ∑ q : RawProductIndex A B sign j.castSucc μ, ((wordSplits w).map fun uv =>
      (left q).jet uv.1 z * liftedDefect (right q) uv.2 dir z +
        liftedDefect (left q) uv.1 dir z * (right q).jet uv.2 z).sum := by
  classical
  let V := rawProductEvaluation A B sign j.castSucc μ
    room T.input L left right hl hr
  have hjet := rawProductEvaluation_jet_eq (A := A) (B := B) sign j.castSucc μ
    room T.input L left right hl hr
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
      (rawJetDifferentiable T sign j hopen hroom (left a.1) z hz a.2.1).mul
        (rawJetDifferentiable T sign j hopen hroom (right a.1) z hz a.2.2)
    have heq : V.jet w =ᶠ[𝓝 z] (fun y => (l.map fun a => f a y).sum) := by
      filter_upwards [hopen.mem_nhds hz] with y hy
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
        fderiv_mul (rawJetDifferentiable T sign j hopen hroom (left a.1) z hz a.2.1)
          (rawJetDifferentiable T sign j hopen hroom (right a.1) z hz a.2.2)
      simp only [hfd, liftedDefect, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [list_sum_congr l _ _ hmul]
    simp [l, List.map_flatMap, list_sum_flatMap, List.map_map, Finset.sum_map_toList, Function.comp_def]

private structure PolyChainFactor (n k s : ℕ) (d : ℕ) (P : Space d → Prop) where
  coef : ℂ → ℂ
  inputIdx : Fin s
  label : Space d
  subword : List (ComplexDerivativeSlot (n + k))
  memP : P label

variable (A : PacketTuple C s) (sign : Bool) (j : Fin m)
  {W_req : PacketRequest m n k b} (T : PacketTest F n b W_req)
  {room : Set ℂ} (L : Tag) (P : Space j.val → Prop)
  (E_in : ∀ (e : Fin s) (β : Space j.val), P β →
    LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩)
      room T.input)
  (hL : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L)

private def chainValue (t : PolyChainFactor n k s j.val P)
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
private def polyChainFactors (q : PacketPolynomial s) (π : Space j.val)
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
      let D := room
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

private theorem polyChainFactors_exact
    (hopen : IsOpen room) (hroom : room ⊆ (T.geometry.room sign j).domain)
    (direction : DefectDirection (n + k)) (z : ℂ)
    (hz : z ∈ room) (q : PacketPolynomial s) :
    ∀ (π : Space j.val)
      (hπ : ∀ β ∈ polyRawSourcePrefixes A sign q j.castSucc π, P β)
      (w : List (ComplexDerivativeSlot (n + k))),
      liftedDefect (polyRawScopedEval A sign j.castSucc T
          room L P E_in hL q π hπ).1 w direction z =
        ((polyChainFactors A sign j T L P E_in hL q π hπ w).map
          fun t => chainValue A sign j T P E_in t direction z).sum := by
  let D := room
  induction q with
  | constant c =>
    intro π hπ w
    cases direction with
    | independent a =>
      simp only [polyChainFactors, List.map_nil, List.sum_nil, liftedDefect]
      have h1 : (polyRawScopedEval A sign j.castSucc T room L P E_in hL
          (.constant c) π hπ).1.jet ((a, true) :: w) z = 0 := rfl
      have h2 : (polyRawScopedEval A sign j.castSucc T room L P E_in hL
          (.constant c) π hπ).1.jet ((a, false) :: w) z = 0 := rfl
      simp [h1, h2]
    | path =>
      simp only [polyChainFactors, List.map_nil, List.sum_nil, liftedDefect]
      have hjet : (polyRawScopedEval A sign j.castSucc T
          room L P E_in hL (.constant c) π hπ).1.jet w =
          fun _ => (if w = [] then (if π = 0 then c else 0) else 0) := rfl
      rw [hjet]
      simp [zero_apply]
  | input e =>
    intro π hπ w
    simp only [polyChainFactors, List.map_singleton, List.sum_singleton, chainValue, one_mul]
    have hjet : (polyRawScopedEval A sign j.castSucc T
        room L P E_in hL (.input e) π hπ).1.jet =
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
      have hdf := rawJetDifferentiable T sign j hopen hroom Rf.1 z hz w
      have hdg := rawJetDifferentiable T sign j hopen hroom Rg.1 z hz w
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
      sign j π T L hopen hroom (fun fib => (left fib).1) (fun fib => (right fib).1)
      (fun fib => (left fib).2) (fun fib => (right fib).2) w direction z hz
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

private theorem polyChainFactors_provenance (q : PacketPolynomial s) :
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

private def polyChainCount (Nf Ns : ℕ) : PacketPolynomial s → ℕ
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

private theorem polyChainFactors_length_le (Nf K : ℕ) (q : PacketPolynomial s) :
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

private def polyCoefCoeff₁ (Nf Ns : ℝ) : PacketPolynomial s → ℝ
  | .constant _ => 0
  | .input _ => 0
  | .add f g => polyCoefCoeff₁ Nf Ns f + polyCoefCoeff₁ Nf Ns g
  | .mul f g =>
      polyRawLogCoeff₁ 1 Nf Ns f + polyRawLogCoeff₁ 1 Nf Ns g +
        polyCoefCoeff₁ Nf Ns f + polyCoefCoeff₁ Nf Ns g

private def polyCoefCoeff₀ (Nf Ns : ℝ) : PacketPolynomial s → ℝ
  | .constant _ => 0
  | .input _ => 0
  | .add f g => polyCoefCoeff₀ Nf Ns f + polyCoefCoeff₀ Nf Ns g
  | .mul f g =>
      polyRawLogCoeff₀ 1 0 Nf Ns f + polyRawLogCoeff₀ 1 0 Nf Ns g +
        polyCoefCoeff₀ Nf Ns f + polyCoefCoeff₀ Nf Ns g

private theorem polyCoefCoeff₁_nonneg (Nf Ns : ℝ) (hNf : 0 ≤ Nf) (hNs : 0 ≤ Ns)
    (q : PacketPolynomial s) : 0 ≤ polyCoefCoeff₁ Nf Ns q := by
  induction q with
  | constant _ => exact le_rfl
  | input _ => exact le_rfl
  | add f g ihf ihg => exact add_nonneg ihf ihg
  | mul f g ihf ihg =>
    exact add_nonneg (add_nonneg
      (add_nonneg (polyRawLogCoeff₁_nonneg 1 Nf Ns zero_le_one hNf hNs f)
        (polyRawLogCoeff₁_nonneg 1 Nf Ns zero_le_one hNf hNs g)) ihf) ihg

private theorem polyCoefCoeff₀_nonneg (Nf Ns : ℝ) (hNf : 0 ≤ Nf) (hNs : 0 ≤ Ns)
    (q : PacketPolynomial s) : 0 ≤ polyCoefCoeff₀ Nf Ns q := by
  induction q with
  | constant _ => exact le_rfl
  | input _ => exact le_rfl
  | add f g ihf ihg => exact add_nonneg ihf ihg
  | mul f g ihf ihg =>
    exact add_nonneg (add_nonneg
      (add_nonneg (polyRawLogCoeff₀_nonneg 1 0 Nf Ns le_rfl hNf hNs f)
        (polyRawLogCoeff₀_nonneg 1 0 Nf Ns le_rfl hNf hNs g)) ihf) ihg

private theorem polyChainFactors_coef_logLe
    (Y Nf : ℝ) (K : ℕ) (hY : 0 ≤ Y) (hNf0 : 0 ≤ Nf)
    (z : ℂ) (hz : z ∈ room)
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
        room L P E_in hL Y Nf K hY hNf0 z hz W f
        (fun e he => hBin e (Or.inl he)) fib.val.1 hπ_f (hfib_f fib) uv.1 hsub1 huv1).trans
        (polyRawLogBound_affine Y 1 0 Nf Ns Y hNf0 hNs0 (by linarith) f)
      have hcoef_g := ihg (fun e he => hBin e (Or.inr he)) fib.val.2 hπ_g (hfib_g fib)
        uv.2 hsub2 huv2 t0 ht0
      have hmul := logPlusNorm_mul_le
        ((polyRawScopedEval A sign j.castSucc T room L P E_in hL f
          fib.val.1 hπ_f).1.jet uv.1 z)
        (t0.coef z)
      simp only [polyCoefCoeff₁, polyCoefCoeff₀]
      nlinarith
    · simp only [chainScaleRight, List.mem_map] at ht
      obtain ⟨t0, ht0, rfl⟩ := ht
      have hjet_g := (polyRawScopedEval_jet_logLe A sign j.castSucc T
        room L P E_in hL Y Nf K hY hNf0 z hz W g
        (fun e he => hBin e (Or.inr he)) fib.val.2 hπ_g (hfib_g fib) uv.2 hsub2 huv2).trans
        (polyRawLogBound_affine Y 1 0 Nf Ns Y hNf0 hNs0 (by linarith) g)
      have hcoef_f := ihf (fun e he => hBin e (Or.inl he)) fib.val.1 hπ_f (hfib_f fib)
        uv.1 hsub1 huv1 t0 ht0
      have hmul := logPlusNorm_mul_le (t0.coef z)
        ((polyRawScopedEval A sign j.castSucc T room L P E_in hL g
          fib.val.2 hπ_g).1.jet uv.2 z)
      simp only [polyCoefCoeff₁, polyCoefCoeff₀]
      nlinarith

private theorem liftedDefect_congr_on_open {d : ℕ}
    {g₁ g₂ : LiftedFunction Tag d} {D₁ D₂ : Set ℂ} {input : ℂ → ComplexSpace d}
    (V₁ : LiftedEvaluation g₁ D₁ input) (V₂ : LiftedEvaluation g₂ D₂ input)
    {U : Set ℂ} (hU : IsOpen U) {z : ℂ} (hz : z ∈ U)
    (hjet : ∀ (u : List (ComplexDerivativeSlot d)), ∀ w ∈ U, V₁.jet u w = V₂.jet u w)
    (word : List (ComplexDerivativeSlot d)) (direction : DefectDirection d) :
    liftedDefect V₁ word direction z = liftedDefect V₂ word direction z := by
  cases direction with
  | independent m₀ =>
    change V₁.jet ((m₀, true) :: word) z - Complex.I * V₁.jet ((m₀, false) :: word) z =
      V₂.jet ((m₀, true) :: word) z - Complex.I * V₂.jet ((m₀, false) :: word) z
    rw [hjet _ z hz, hjet _ z hz]
  | path =>
    have heq : V₁.jet word =ᶠ[𝓝 z] V₂.jet word := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact hjet word w hw
    change fderiv ℝ (V₁.jet word) z Complex.I - Complex.I * fderiv ℝ (V₁.jet word) z 1 =
      fderiv ℝ (V₂.jet word) z Complex.I - Complex.I * fderiv ℝ (V₂.jet word) z 1
    rw [heq.fderiv_eq]

private theorem polyOutRequested_raw
    (A : PacketTuple C s) (p : PacketPolynomial s)
    {W : PacketRequest m n k b} {sign : Bool} {j : Fin m}
    {s_atom : Bool} {α : PacketLabel m}
    (ha : RequestedSourceObject W sign j
      (PacketAtom.raw s_atom α : PacketAtom (polyOrdinaryTerminalCore A p))) :
    ∃ α₀ : Space j.val, s_atom = sign ∧ α = ⟨j.castSucc, α₀⟩ ∧
      W.RequestedMainLabel sign ⟨j.castSucc, α₀⟩ := by
  rcases ha with ⟨α₀, h, hmem⟩ | ⟨_, h⟩ | ⟨_, _, h, _⟩
  · cases h
    exact ⟨α₀, rfl, rfl, hmem⟩
  · cases h
  · cases h

/-- Request membership of a raw occurrence passes to each input prefix
of that occurrence, with its owner retained.
Source: 03-separation.tex:91–147 and 04-calculus.tex:95–109,245–313. -/
private theorem polyPrefixRequested (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} {sign : Bool} {α : PacketLabel m}
    (used : R.RequestedMainLabel sign α)
    (β : Space α.1.val) (hβ : β ∈ polyRawSourcePrefixes A sign p α.1 α.2) :
    (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).RequestedMainLabel
      sign ⟨α.1, β⟩ := by
  let W := polyTransitionClosure A p R
  rcases used with hl | ⟨v, hv, hb, rfl, rfl, ho⟩
  · have hs : (sign, (⟨α.1, β⟩ : PacketLabel m)) ∈ polySourceLabels A p W :=
      Finset.mem_biUnion.mpr ⟨(sign, α), Finset.mem_union_left _ hl,
        Finset.mem_image.mpr ⟨β, hβ, rfl⟩⟩
    exact Or.inl (Finset.mem_union_right _ hs)
  · let u := { v with label := (⟨v.label.1, β⟩ : PacketLabel m) }
    have h : u ∈ polySourceDomainUses A p W.domainUses := by
      refine List.mem_flatMap.mpr ⟨v, List.mem_append_left _ hv, ?_⟩
      rw [hb]
      exact List.mem_map.mpr ⟨β, Finset.mem_toList.mpr hβ, by simp only [u, hb]⟩
    exact Or.inr ⟨u, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)),
      hb, rfl, rfl, ho⟩

end RawProductDefects

section Leaves

variable (A : LooseSourceTuple C s) (p : PacketPolynomial s)

/- Source: 04-calculus.tex:305–310,407–452.
Fix each input transport pair, then choose one preliminary base loss cut to
bound the chain-rule coefficients. The resulting source functions and their
prefactors precede every later numerical level. Combine a later base event
and finitely many input events before all source indices; recover the original
input slot and whole input cost for cost largeness, including joins. -/
set_option maxHeartbeats 2000000 in
/-- Supported sources of the polynomial raw
defects, at every threshold refining a fixed one, with their loss conditions.
Cutoff sources retain their base costs; join sources retain a controlled
fraction of their precision and the reserved precision comparison.
Source: 04-calculus.tex:305–310,407–452. -/
theorem polyRawSources_exists {R Q : PacketRequest m n k b}
    (h_src : (polyPrepReq A.toPacketTuple A.evaluationMap p R).Refines Q)
    (ι : Type) (A_base : ControlledPacketTests F b Q ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i))
    (B_base : DifferentiatedPacketBounds A_base E_base) (K : ℝ)
    {kappa offset : ℝ} (hkappa : 0 ≤ kappa) (hoffset : 0 ≤ offset)
    (_hL : PolyRawLoss A.toPacketTuple A.evaluationMap p h_src A_base E_base B_base kappa offset)
    (hLJ : PolyRawJoinLoss A.toPacketTuple A.evaluationMap p h_src A_base E_base B_base kappa offset)
    (_hG : PacketLabelGrowth A_base E_base (polyPrepReq A.toPacketTuple A.evaluationMap p R) K)
    (_hside : polySideNeed A p R K ≤ R.minimumSideWeight) :
    ∃ H_s : RateThreshold m,
      (∀ e ∈ H_s.comparisons, ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1) ∧
      ∀ H : RateThreshold m, (∀ e ∈ H_s.comparisons, e ∈ H.comparisons) →
        (∀ e ∈ H.comparisons, ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1) →
        Nonempty (PolySourcePart A p h_src ι A_base E_base B_base H) := by
  classical
  let R_src := polyOrdinarySourceRequest A.toPacketTuple p
    (polyTransitionClosure A.toPacketTuple p R)
  let P_prep := commonSourcePreparation A R_src
  have hside_e : ∀ e : Fin s, (A.evaluationMap e).sideNeed R_src K ≤ R_src.minimumSideWeight :=
    fun e => polyInput_sideNeed_le A p R K _hside e
  have hbounds := fun e : Fin s => (A.evaluationMap e).boundsOfBase ι R_src Q
    ((P_prep.source e).trans h_src) A_base E_base K B_base
    (PacketLabelGrowth.of_refines (P_prep.source e) _hG) (hside_e e)
  let Bin := fun e => (hbounds e).choose
  have hout : ∀ e, PreparedBoundsOutput B_base (Bin e) := fun e => (hbounds e).choose_spec
  have h_ov_e : ∀ e : Fin s, (R_src.overlay Q).Refines Q := fun e =>
    PacketRequest.overlay_refines_right
      (((A.evaluationMap e).refines R_src).trans ((P_prep.source e).trans h_src))
  let E_in_ov := fun (e : Fin s) (i : ι) =>
    preparedOverlayEvaluation (A.evaluationMap e).prepare (A.evaluationMap e).refines
      (A.evaluationMap e).evaluateOn ((P_prep.source e).trans h_src) (E_base i)
  have hQ : ∀ {w}, w ∈ (R.overlay Q).derivatives → ∀ u, u.Sublist w →
      u ∈ (R_src.overlay Q).derivatives :=
    fun hw u hu =>
      (polyOrdinarySourceRequest_refines A.toPacketTuple p
        (polyTransitionClosure A.toPacketTuple p R)).2.2.1
        ((polyTransitionClosure_refines A.toPacketTuple p R).2.2.1
          (R.derivatives_sublist _ hw u hu))
  let r_set : Finset ℝ :=
    insert B_base.joinReserve (Finset.univ.image fun e : Fin s => (Bin e).joinReserve)
  have hr_ne : r_set.Nonempty := Finset.insert_nonempty _ _
  let r_max : ℝ := r_set.sup' hr_ne id
  have hr_base : B_base.joinReserve ≤ r_max :=
    Finset.le_sup' (s := r_set) id (Finset.mem_insert_self _ _)
  have hr_in : ∀ e : Fin s, (Bin e).joinReserve ≤ r_max := fun e =>
    Finset.le_sup' (s := r_set) id
      (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem (fun d : Fin s => (Bin d).joinReserve) (Finset.mem_univ e)))
  have hr_pos : 0 < r_max := B_base.joinReserve_positive.trans_le hr_base
  have hr_lt_one : r_max < 1 := by
    rw [Finset.sup'_lt_iff]
    rintro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact B_base.joinReserve_lt_one
    · rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
      exact (Bin e).joinReserve_lt_one
  let lam : ℝ := (1 + r_max) / 2
  let joinReserve : ℝ := (1 + r_max) / 2
  have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
  have hlam_lt : lam < 1 := by dsimp only [lam]; linarith
  have hres_base : B_base.joinReserve ≤ joinReserve := by dsimp only [joinReserve]; linarith
  have hres_lt_one : joinReserve < 1 := by dsimp only [joinReserve]; linarith
  have hres_lam : r_max ≤ joinReserve * lam := by
    have hsq : 0 ≤ ((1 - r_max) / 2) ^ 2 := sq_nonneg _
    dsimp only [joinReserve, lam]
    nlinarith
  have hres_in : ∀ e : Fin s, (Bin e).joinReserve ≤ joinReserve * lam :=
    fun e => (hr_in e).trans hres_lam
  let p_set : Finset ℝ :=
    insert 1 (insert B_base.sourcePrecision
      (Finset.univ.image fun e : Fin s => (Bin e).sourcePrecision))
  have hp_ne : p_set.Nonempty := Finset.insert_nonempty _ _
  let p_min : ℝ := p_set.inf' hp_ne id
  have hp_one : p_min ≤ 1 := Finset.inf'_le (s := p_set) id (Finset.mem_insert_self _ _)
  have hp_base : p_min ≤ B_base.sourcePrecision :=
    Finset.inf'_le (s := p_set) id (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hp_in : ∀ e : Fin s, p_min ≤ (Bin e).sourcePrecision := fun e =>
    Finset.inf'_le (s := p_set) id
      (Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem (fun d : Fin s => (Bin d).sourcePrecision) (Finset.mem_univ e))))
  have hp_pos : 0 < p_min := by
    rw [Finset.lt_inf'_iff]
    rintro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact one_pos
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact B_base.sourcePrecision_positive
      · rcases Finset.mem_image.mp hx with ⟨e, _, rfl⟩
        exact (Bin e).sourcePrecision_positive
  let Nf_nat : ℕ := polyRequestMaxFiberCard A.toPacketTuple p (polyGrowthLabels R)
  let Nf : ℝ := (Nf_nat : ℝ)
  have hNf0 : 0 ≤ Nf := Nat.cast_nonneg _
  let K_w : ℕ := R.derivatives.sup List.length
  let Ns : ℝ := ((2 ^ K_w : ℕ) : ℝ)
  have hNs0 : 0 ≤ Ns := Nat.cast_nonneg _
  let D₁ : ℝ := polyCoefCoeff₁ Nf Ns p
  let D₀ : ℝ := polyCoefCoeff₀ Nf Ns p
  have hD₁0 : 0 ≤ D₁ := polyCoefCoeff₁_nonneg Nf Ns hNf0 hNs0 p
  have hD₀0 : 0 ≤ D₀ := polyCoefCoeff₀_nonneg Nf Ns hNf0 hNs0 p
  let ae : Fin s → ℝ := fun e => (hout e).loss_transport.choose
  let be : Fin s → ℝ := fun e => (hout e).loss_transport.choose_spec.choose
  have hae : ∀ e, 0 ≤ ae e := fun e => (hout e).loss_transport.choose_spec.choose_spec.1
  have hbe : ∀ e, 0 ≤ be e := fun e => (hout e).loss_transport.choose_spec.choose_spec.2.1
  have hcut := fun e => (hout e).loss_transport.choose_spec.choose_spec.2.2.1
  have hjoin := fun e => (hout e).loss_transport.choose_spec.choose_spec.2.2.2
  let A_sum : ℝ := ∑ e : Fin s, ae e
  let B_sum : ℝ := ∑ e : Fin s, be e
  have hAsum0 : 0 ≤ A_sum := Finset.sum_nonneg fun e _ => hae e
  have hBsum0 : 0 ≤ B_sum := Finset.sum_nonneg fun e _ => hbe e
  let ε : ℝ := (1 - lam) * p_min * p_min / (D₁ + 1)
  have hε : 0 < ε :=
    div_pos (mul_pos (mul_pos (by linarith) hp_pos) hp_pos) (by linarith)
  let eta0 : ℝ := ε / (A_sum + 1)
  have heta0 : 0 < eta0 := div_pos hε (by linarith)
  have hAsum_eta : A_sum * eta0 ≤ ε := by
    dsimp only [eta0]
    rw [mul_div_assoc', div_le_iff₀ (by linarith : 0 < A_sum + 1)]
    nlinarith
  obtain ⟨Kpre, Hpre, hHpre_expr, hpre⟩ := B_base.sourceLossEvent eta0 heta0
  let c0 : ℝ := max 0 Kpre
  have hc0 : 0 ≤ c0 := le_max_left _ _
  let H_mod : RateThreshold m := ⟨Hpre.comparisons ++ B_base.threshold.comparisons⟩
  have hH_mod_expr : ∀ e ∈ H_mod.comparisons,
      ∃ t ∈ A_base.threshold.comparisons, e.1 = t.1 := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hHpre_expr e he
    · exact B_base.threshold_expressions e he
  have hbase_pre : NumericalSourceLossBounds A_base E_base B_base.toUniformPacketBounds
      B_base.fixedSourceLossData eta0 c0 H_mod :=
    (hpre c0 H_mod (le_max_right _ _)
      (fun e he => List.mem_append_left _ he)).2
      (fun e he => List.mem_append_right _ he)
  let C_loss : ℝ := A_sum * c0 + B_sum
  have hCloss0 : 0 ≤ C_loss := add_nonneg (mul_nonneg hAsum0 hc0) hBsum0
  let c_mult : ℝ := D₁ * C_loss + D₀
  let H_s : RateThreshold m :=
    ⟨B_base.threshold.comparisons ++
      ((List.finRange s).flatMap fun e => (Bin e).threshold.comparisons) ++
      H_mod.comparisons⟩
  let C_set : Finset ℝ :=
    insert B_base.constant (Finset.univ.image fun e : Fin s => (Bin e).constant)
  let C_max : ℝ := C_set.sup' (Finset.insert_nonempty _ _) id
  have hC_in : ∀ e : Fin s, (Bin e).constant ≤ C_max := fun e =>
    Finset.le_sup' (s := C_set) id
      (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem (fun d : Fin s => (Bin d).constant) (Finset.mem_univ e)))
  let prefactorBound : ℝ := C_max * Real.exp c_mult
  let rawSourcePrecision : ℝ := lam * p_min
  let S_max : ℕ := Finset.univ.sup fun e : Fin s => (Bin e).sourceCount
  let rawSourceCount : ℕ := polyChainCount Nf_nat (2 ^ K_w) p * S_max
  refine ⟨H_s, ?_, ?_⟩
  · intro comp hcomp
    simp only [H_s, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and] at hcomp
    rcases hcomp with (hcomp | ⟨e, hcomp⟩) | hcomp
    · exact B_base.threshold_expressions comp hcomp
    · exact (Bin e).threshold_expressions comp hcomp
    · exact hH_mod_expr comp hcomp
  · intro H hHs hH_expr
    have hready_base : ∀ i u, H.Ready (A_base.test i).path u →
        B_base.threshold.Ready (A_base.test i).path u :=
      fun i u hr comp hcomp =>
        hr comp (hHs comp (List.mem_append_left _ (List.mem_append_left _ hcomp)))
    have hready_in : ∀ e i u, H.Ready (A_base.test i).path u →
        (Bin e).threshold.Ready (A_base.test i).path u :=
      fun e i u hr comp hcomp =>
        hr comp (hHs comp (List.mem_append_left _
          (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, List.mem_finRange e, hcomp⟩))))
    have hready_mod : ∀ i u, H.Ready (A_base.test i).path u →
        H_mod.Ready (A_base.test i).path u :=
      fun i u hr comp hcomp =>
        hr comp (hHs comp (List.mem_append_right _ hcomp))
    have reads := polyOperandReadsOfBounds A.toPacketTuple A.evaluationMap p h_src
      A_base E_base Bin H hready_in
    have cover (i : ι) (z : ℂ) (hw : (A_base.test i).InWindow H z.re) :=
      (polyEvalOfBase_coverAt A.toPacketTuple A.evaluationMap p h_src (E_base i)
        (reads i z hw) (B_base.coverage i z ⟨hw.1, hready_base i _ hw.2⟩)).1
    have outRef := polyOverlay_refines_right A.toPacketTuple A.evaluationMap p h_src
    let mask (i : ι) (sign : Bool) (j : Fin m) (α : Space j.val) (c : ℂ → ℂ) (z : ℂ) :=
      if (A_base.test i).MainDemandAt R sign ⟨j.castSucc, α⟩ z then c z else 0
    let bundledFor : ∀ (i : ι) (sign : Bool) (j : Fin m) (s_atom : Bool)
        (α : PacketLabel m)
        (_ : RequestedSourceObject (R.overlay Q) sign j
          (PacketAtom.raw s_atom α : PacketAtom (polyOrdinaryTerminalCore A.toPacketTuple p)))
        (word : List (ComplexDerivativeSlot (n + k)))
        (_ : word ∈ (R.overlay Q).derivatives)
        (_ : DefectDirection (n + k)),
        List (BundledPolySource A.toPacketTuple A.evaluationMap p h_src A_base E_base B_base
          i sign j H (lam * p_min) (C_max * Real.exp c_mult) joinReserve) :=
      fun i sign j s_atom α ha word hw direction =>
      let hraw := polyOutRequested_raw A.toPacketTuple p ha
      let α₀ : Space j.val := hraw.choose
      have hα₀_mem : R.RequestedMainLabel sign ⟨j.castSucc, α₀⟩ := hraw.choose_spec.2.2
      let P : Space j.val → Prop := fun β =>
        β ∈ polyRawSourcePrefixes A.toPacketTuple sign p j.castSucc α₀
      let D_room := ((A_base.test i).geometry.room sign j).domain ∩
        (polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src (E_base i)).domain sign ⟨j.castSucc, α₀⟩
      let L := (E_base i).lift sign j
      let E_in : ∀ (e : Fin s) (β : Space j.val), P β →
          LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room (A_base.test i).input :=
        fun e β hβ => liftedEvaluation_restrict ((E_in_ov e i).raw sign ⟨j.castSucc, β⟩)
          (fun _ hw' => polyEvalOfBase_factor A.toPacketTuple A.evaluationMap p h_src (E_base i)
            (sign := sign) (j := j) (α := α₀) e β hβ hw'.2)
      have hL_in : ∀ (e : Fin s) (β : Space j.val) (hβ : P β), (E_in e β hβ).lift = L := by
        intro e β hβ
        change ((E_in_ov e i).raw sign ⟨j.castSucc, β⟩).lift = (E_base i).lift sign j
        rw [(E_in_ov e i).raw_lift sign j β]
        exact congrFun (congrFun ((A.evaluationMap e).evaluateOverlay_lift ((P_prep.source e).trans h_src) (E_base i)) sign) j
      have hα₀ : ∀ β ∈ polyRawSourcePrefixes A.toPacketTuple sign p j.castSucc α₀, P β :=
        fun _ h => h
      let CF := polyChainFactors A.toPacketTuple sign j (A_base.test i)
        L P E_in hL_in p α₀ hα₀ word
      listFlatMapMem CF fun t ht =>
        let ha_in : RequestedSourceObject (R_src.overlay Q) sign j
            (PacketAtom.raw sign ⟨j.castSucc, t.label⟩) :=
          Or.inl ⟨t.label, rfl, polyPrefixRequested A.toPacketTuple p hα₀_mem t.label t.memP⟩
        let hw_in : t.subword ∈ (R_src.overlay Q).derivatives :=
          hQ hw t.subword (polyChainFactors_provenance A.toPacketTuple sign j (A_base.test i)
            L P E_in hL_in p α₀ hα₀ word t ht).2.1
        let S_in := (Bin t.inputIdx).sources i sign j
          (PacketAtom.raw sign ⟨j.castSucc, t.label⟩) ha_in t.subword hw_in direction
        finList S_in.count fun q_in =>
          mkBundledPolySource A.toPacketTuple A.evaluationMap p h_src A_base E_base B_base
            (h_ov_e t.inputIdx) (hout t.inputIdx) hready_base
            (PacketAtom.raw sign ⟨j.castSucc, t.label⟩) ha_in t.subword hw_in direction q_in
            (mask i sign j α₀ t.coef) lam p_min c_mult C_max joinReserve
            hlam_pos hlam_lt hp_pos hp_base (hp_in t.inputIdx) (hC_in t.inputIdx)
            hres_base (hres_in t.inputIdx)
            (fun z hz_act hr => by
              let idx₁ : PacketSourceIndex (Bin t.inputIdx).toUniformPacketBounds :=
                ⟨i, sign, j, PacketAtom.raw sign ⟨j.castSucc, t.label⟩,
                  ha_in, t.subword, hw_in, direction, q_in⟩
              let U := idx₁.term.cost z
              have hU_pos : 0 < U := idx₁.term.cost_positive z hz_act.1.1.1.1 hz_act.1.1.2.2 hz_act.2
              by_cases use : (A_base.test i).MainDemandAt R sign ⟨j.castSucc, α₀⟩ z
              case neg =>
                have hnonneg : 0 ≤ c_mult := add_nonneg (mul_nonneg hD₁0 hCloss0) hD₀0
                have hpos : 0 < 1 - lam := sub_pos.mpr hlam_lt
                have hp := idx₁.term.precision_positive
                simp only [mask, if_neg use, logPlusNorm, norm_zero, max_eq_left zero_le_one,
                  Real.log_one]
                exact add_nonneg (mul_nonneg (mul_nonneg hpos.le hp.le) hU_pos.le) hnonneg
              rw [show mask i sign j α₀ t.coef z = t.coef z from if_pos use]
              have hinside : z ∈ D_room :=
                ⟨(A_base.test i).weaken_domain_subset (h_ov_e t.inputIdx) hz_act.1.1.1.1,
                  cover i z ⟨hz_act.1.1.2.1, hr⟩ _ _
                    (mainDemandAt_same_backstep (A_base.test i) outRef rfl use)⟩
              have hinv_pos : 0 < p_min⁻¹ := inv_pos.mpr hp_pos
              let Y := (A_sum * eta0) * (p_min⁻¹ * U) + C_loss
              have hY0 : 0 ≤ Y := add_nonneg
                (mul_nonneg (mul_nonneg hAsum0 heta0.le) (mul_nonneg hinv_pos.le hU_pos.le)) hCloss0
              have hNf_α₀ : (polyMaxFiberCard A.toPacketTuple sign p j.castSucc α₀ : ℝ) ≤ Nf :=
                Nat.cast_le.mpr (polyMaxFiberCard_le_request A.toPacketTuple p (mem_polyGrowthLabels hα₀_mem))
              have hwK : word.length ≤ K_w := Finset.le_sup hw
              have hBin_all : ∀ (e' : Fin s), p.UsesInput e' → ∀ (β : Space j.val) (hβ : P β)
                  (u : List (ComplexDerivativeSlot (n + k))),
                  u.Sublist word → logPlusNorm ((E_in e' β hβ).jet u z) ≤ Y := by
                intro e' _ β hβ u hsub
                have hjet := PreparedBoundsOutput.active_raw_jet_logLe_numerical
                  (h_ov_e t.inputIdx) (h_ov_e e') (hout t.inputIdx)
                  (hae e') (hcut e') (hjoin e') heta0.le hc0 hbase_pre
                  hp_pos hp_one (hp_in t.inputIdx) idx₁ hz_act
                  (hready_mod i z.re hr) (hready_in e' i z.re hr) (β := β)
                  (mainDemandAt_same_backstep (A_base.test i) (h_ov_e e') rfl
                    (polyOperandDemand A p use β hβ)) (hQ hw u hsub)
                have hle_a : ae e' ≤ A_sum :=
                  Finset.single_le_sum (f := ae) (fun d _ => hae d) (Finset.mem_univ e')
                have hle_b : be e' ≤ B_sum :=
                  Finset.single_le_sum (f := be) (fun d _ => hbe d) (Finset.mem_univ e')
                have hmul := mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hle_a heta0.le)
                  (mul_nonneg hinv_pos.le hU_pos.le)
                have hconst := add_le_add (mul_le_mul_of_nonneg_right hle_a hc0) hle_b
                exact hjet.trans (add_le_add hmul hconst)
              have hcoef_Y := polyChainFactors_coef_logLe A.toPacketTuple sign j (A_base.test i)
                L P E_in hL_in Y Nf K_w hY0 hNf0 z
                hinside word p hBin_all α₀ hα₀ hNf_α₀
                word (List.Sublist.refl word) hwK t ht
              have hD1_ε : D₁ * ε ≤ (1 - lam) * p_min * p_min := by
                dsimp only [ε]
                have hpos : 0 < D₁ + 1 := by linarith
                rw [mul_div_assoc', div_le_iff₀ hpos]
                have : 0 ≤ (1 - lam) * p_min * p_min :=
                  mul_nonneg (mul_nonneg (by linarith) hp_pos.le) hp_pos.le
                nlinarith
              have hD1_ν : D₁ * (A_sum * eta0) ≤ (1 - lam) * p_min * p_min :=
                (mul_le_mul_of_nonneg_left hAsum_eta hD₁0).trans hD1_ε
              have hD1_inv : D₁ * (A_sum * eta0) * p_min⁻¹ ≤ (1 - lam) * p_min := by
                have h1 := mul_le_mul_of_nonneg_right hD1_ν hinv_pos.le
                have h2 : (1 - lam) * p_min * p_min * p_min⁻¹ = (1 - lam) * p_min := by
                  rw [mul_assoc ((1 - lam) * p_min), mul_inv_cancel₀ hp_pos.ne', mul_one]
                linarith
              have hp_prec : p_min ≤ idx₁.term.precision :=
                (hp_in t.inputIdx).trans ((Bin t.inputIdx).source_precision _ _ _ _ _ _ _ _ _)
              have hprec_le : (1 - lam) * p_min ≤ (1 - lam) * idx₁.term.precision :=
                mul_le_mul_of_nonneg_left hp_prec (by linarith)
              have hterm_le : (D₁ * (A_sum * eta0) * p_min⁻¹) * U ≤
                  ((1 - lam) * idx₁.term.precision) * U :=
                mul_le_mul_of_nonneg_right (hD1_inv.trans hprec_le) hU_pos.le
              dsimp only [D₁, D₀, Ns, Y, c_mult] at hcoef_Y ⊢
              linarith)
    have hraw_losses : ∀ epsilon : ℝ, 0 < epsilon →
        EventuallyInFamilyThreshold A_base (fun K cut =>
          0 ≤ K ∧ ((∀ e ∈ H.comparisons, e ∈ cut.comparisons) →
            (∀ e ∈ B_base.threshold.comparisons, e ∈ cut.comparisons) →
            ∀ i sign j s_atom α ha word hw direction
              (q : Fin (bundledFor i sign j s_atom α ha word hw direction).length),
              PolyTermLosses A.toPacketTuple A.evaluationMap p h_src A_base E_base i (.raw s_atom α)
                ((bundledFor i sign j s_atom α ha word hw direction).get q).source
                epsilon K B_base.joinWeight joinReserve cut)) := by
      intro epsilon hε
      have hden : (0 : ℝ) < kappa + 1 := by linarith
      set eta : ℝ := epsilon / (kappa + 1) with heta_def
      have heta_pos : 0 < eta := by rw [heta_def]; exact div_pos hε hden
      have heta_nn : 0 ≤ eta := heta_pos.le
      have heta_le : eta ≤ epsilon := by
        rw [heta_def, div_le_iff₀ hden]
        nlinarith
      have hfactor_eta : kappa * eta ≤ epsilon := by
        rw [heta_def]
        calc
          kappa * (epsilon / (kappa + 1))
              = kappa * epsilon / (kappa + 1) := by ring
          _ ≤ epsilon := by
            rw [div_le_iff₀ hden]
            nlinarith
      rcases B_base.sourceLossEvent eta heta_pos with ⟨Kb, Hb, hHb_expr, hbase_ev⟩
      have hinputs : EventuallyInFamilyThreshold A_base (fun Ki Hi =>
          ∀ (e : Fin s) (_ : e ∈ List.finRange s),
            0 ≤ Ki ∧ ((∀ t ∈ (Bin e).threshold.comparisons, t ∈ Hi.comparisons) →
              NumericalSourceLossBounds (A_base.weaken (h_ov_e e) rfl) (E_in_ov e)
                (Bin e).toUniformPacketBounds (Bin e).fixedSourceLossData epsilon Ki Hi)) :=
        Hilbert16.OneRateLayers.eventuallyInThreshold_forall_mem A_base (List.finRange s)
          (fun e _ Ki Hi => 0 ≤ Ki ∧
            ((∀ t ∈ (Bin e).threshold.comparisons, t ∈ Hi.comparisons) →
              NumericalSourceLossBounds (A_base.weaken (h_ov_e e) rfl) (E_in_ov e)
                (Bin e).toUniformPacketBounds (Bin e).fixedSourceLossData epsilon Ki Hi))
          (fun e _ => (Bin e).sourceLossEvent epsilon hε)
      rcases hinputs with ⟨Ki, Hi, hHi_expr, hinput_ev⟩
      let c : ℝ := max 0 Kb
      have hc : 0 ≤ c := le_max_left _ _
      let K₀ : ℝ := max c (kappa * c + offset)
      let H₀ : RateThreshold m := ⟨H.comparisons ++ (Hb.comparisons ++ Hi.comparisons)⟩
      refine ⟨K₀, H₀, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hH_expr e he
        · rcases List.mem_append.mp he with he | he
          · exact hHb_expr e he
          · exact hHi_expr e he
      · intro K cut hK hmem
        have hHb_in : ∀ e ∈ Hb.comparisons, e ∈ cut.comparisons :=
          fun e he => hmem e (List.mem_append_right _ (List.mem_append_left _ he))
        have hHi_in : ∀ e ∈ Hi.comparisons, e ∈ cut.comparisons :=
          fun e he => hmem e (List.mem_append_right _ (List.mem_append_right _ he))
        have hconst : c ≤ K := (le_max_left _ _).trans hK
        have haff : kappa * c + offset ≤ K := (le_max_right _ _).trans hK
        refine ⟨hc.trans hconst, ?_⟩
        intro hH_in hBth_in
        have hbase_num : NumericalSourceLossBounds A_base E_base B_base.toUniformPacketBounds
            B_base.fixedSourceLossData eta c cut :=
          (hbase_ev c cut (le_max_right _ _) hHb_in).2 hBth_in
        have hinput_num (e : Fin s) :
            NumericalSourceLossBounds (A_base.weaken (h_ov_e e) rfl) (E_in_ov e)
              (Bin e).toUniformPacketBounds (Bin e).fixedSourceLossData
              epsilon (max 0 Ki) cut :=
          (hinput_ev (max 0 Ki) cut (le_max_right _ _) hHi_in e (List.mem_finRange e)).2
            (fun t ht => hH_in t (hHs t (List.mem_append_left _
              (List.mem_append_right _ (List.mem_flatMap.mpr
                ⟨e, List.mem_finRange e, ht⟩)))))
        have hOfBase (s_b : PacketSourceIndex B_base.toUniformPacketBounds)
            (hready : ∀ u, H.Ready (A_base.test s_b.member).path u →
              B_base.threshold.Ready (A_base.test s_b.member).path u) :
            PolyTermLossesOn A.toPacketTuple A.evaluationMap p h_src A_base E_base s_b.member Q.refines_refl s_b.atom
              (polyOutSourceOfBase A.toPacketTuple A.evaluationMap p h_src
                (E_base s_b.member) hready s_b.term)
              epsilon K B_base.joinWeight joinReserve cut :=
          polyOutTermLosses_ofBase A.toPacketTuple A.evaluationMap p h_src A_base E_base
            B_base hbase_num heta_le hconst joinReserve hres_base s_b Q.refines_refl s_b.atom
            (fun _ hu => PacketTest.sourceDemandAt_mono
              ((A_base.test s_b.member).ownerRegion_weaken_subset Q.refines_refl) hu)
            (by
              intro hn sign' α' word' hw' z hz hreadyCut hl hzD
              refine (_hL.at_source heta_nn hc hbase_num s_b hn sign' α' word' hw' z hz
                hreadyCut hl hzD).trans ?_
              have hcost : 0 ≤ s_b.term.cost z :=
                (s_b.term.cost_positive z (Hilbert16.Blueprint.PacketSourceIndex.mem_room_of_mem_active hz) (Hilbert16.Blueprint.PacketSourceIndex.ready_of_mem_active hz) hz.2).le
              have hmul := mul_le_mul_of_nonneg_right hfactor_eta hcost
              linarith [haff])
            (by
              intro j' hj z hz hreadyCut
              refine JoinFactorsBoundedAt.mono
                (hLJ.join_loss eta c heta_nn hc s_b.member j' z
                  (hbase_num.join_factor_loss s_b j' hj z hz hreadyCut)) ?_
              have hpos : 0 ≤ (A_base.test s_b.member).path.joinCost j' z.re :=
                (joinCost_pos_of_room (A_base.test s_b.member) s_b.sign s_b.band j' hz.1.1.1.1).le
              have hmul := mul_le_mul_of_nonneg_right hfactor_eta hpos
              linarith [haff])
            hready
        intro i sign j s_atom α ha word hw direction q
        let L_b := bundledFor i sign j s_atom α ha word hw direction
        apply (L_b.get q).losses_of_base epsilon K cut hOfBase (.raw s_atom α)
        intro z hz hcutReady hv
        have hmem : L_b.get q ∈ L_b := List.get_mem _ _
        dsimp only [L_b, bundledFor] at hmem
        obtain ⟨t, ht, q_in, heq⟩ := listFlatMapMem_finList_origin _ _ _ hmem
        have hv' := hv
        change (L_b.get q).source.value z ≠ 0 at hv'
        rw [← heq] at hv'
        have horigin := mkBundledPolySource_origin A.toPacketTuple A.evaluationMap p h_src
          A_base E_base B_base (h_ov_e t.inputIdx) (hout t.inputIdx) hready_base
          _ _ _ _ _ q_in (mask i sign j (polyOutRequested_raw A.toPacketTuple p ha).choose t.coef) lam p_min c_mult C_max joinReserve
          hlam_pos hlam_lt hp_pos hp_base (hp_in t.inputIdx) (hC_in t.inputIdx)
          hres_base (hres_in t.inputIdx) _ hv'
        change 1 ≤ epsilon * (L_b.get q).source.cost z
        rw [← heq, horigin.2]
        exact (hinput_num t.inputIdx).cost_large _ z horigin.1 hcutReady
    refine ⟨{
      rawSources := fun i sign j s_atom α ha word hw direction =>
        let L_b := bundledFor i sign j s_atom α ha word hw direction
        { count := L_b.length
          source := fun q => (L_b.get q).source
          atom_domain := fun z hz => cover i z hz.1.2 _ _ hz.2
          exact_sum := fun z hz => by
            let hraw := polyOutRequested_raw A.toPacketTuple p ha
            let α₀ : Space j.val := hraw.choose
            have hs_eq : s_atom = sign := hraw.choose_spec.1
            have hα_eq : α = ⟨j.castSucc, α₀⟩ := hraw.choose_spec.2.1
            have hα₀_mem : R.RequestedMainLabel sign ⟨j.castSucc, α₀⟩ := hraw.choose_spec.2.2
            let P : Space j.val → Prop := fun β =>
              β ∈ polyRawSourcePrefixes A.toPacketTuple sign p j.castSucc α₀
            let D_room := ((A_base.test i).geometry.room sign j).domain ∩
              (polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src (E_base i)).domain sign ⟨j.castSucc, α₀⟩
            let L := (E_base i).lift sign j
            let E_in : ∀ (e : Fin s) (β : Space j.val), P β →
                LiftedEvaluation ((A.core e).raw sign ⟨j.castSucc, β⟩) D_room (A_base.test i).input :=
              fun e β hβ => liftedEvaluation_restrict ((E_in_ov e i).raw sign ⟨j.castSucc, β⟩)
                (fun _ hw' => polyEvalOfBase_factor A.toPacketTuple A.evaluationMap p h_src (E_base i)
                  (sign := sign) (j := j) (α := α₀) e β hβ hw'.2)
            have hL_in : ∀ (e : Fin s) (β : Space j.val) (hβ : P β),
                (E_in e β hβ).lift = L := by
              intro e β hβ
              change ((E_in_ov e i).raw sign ⟨j.castSucc, β⟩).lift = (E_base i).lift sign j
              rw [(E_in_ov e i).raw_lift sign j β]
              exact congrFun (congrFun ((A.evaluationMap e).evaluateOverlay_lift ((P_prep.source e).trans h_src) (E_base i)) sign) j
            have hα₀ : ∀ β ∈ polyRawSourcePrefixes A.toPacketTuple sign p j.castSucc α₀,
                P β :=
              fun _ h => h
            let E_poly := polyEvalOfBase A.toPacketTuple A.evaluationMap p h_src (E_base i)
            let E_scoped := polyRawScopedEval A.toPacketTuple sign j.castSucc (A_base.test i)
              D_room L P E_in hL_in p α₀ hα₀
            have hfun : (polyOrdinaryTerminalCore A.toPacketTuple p).raw sign ⟨j.castSucc, α₀⟩ =
                (polyRawFamily A.toPacketTuple p).raw sign ⟨j.castSucc, α₀⟩ :=
              polyOrdinaryTerminalRaw_nonterminal A.toPacketTuple p sign ⟨j.castSucc, α₀⟩
                (Nat.ne_of_lt j.isLt)
            have hElift : (E_poly.raw sign ⟨j.castSucc, α₀⟩).lift = E_scoped.1.lift := by
              rw [E_scoped.2, E_poly.raw_lift sign j α₀]
              exact congrFun (congrFun ((polyOrdinaryEvaluationMap A p).evaluateOverlay_lift
                h_src (E_base i)) sign) j
            have use : (A_base.test i).MainDemandAt R sign ⟨j.castSucc, α₀⟩ z := by
              rw [← hs_eq, ← hα_eq]
              exact PacketTest.mainDemandAt_mono ((A_base.test i).ownerRegion_weaken_subset outRef)
                (show ((A_base.test i).weaken outRef).MainDemandAt (R.overlay Q) s_atom α z from hz.2)
            have hzD : z ∈ D_room :=
              ⟨(A_base.test i).weaken_domain_subset outRef hz.1.1.1,
                cover i z hz.1.2 _ _ (mainDemandAt_same_backstep (A_base.test i) outRef rfl use)⟩
            have opened : IsOpen D_room :=
              ((A_base.test i).geometry.room sign j).isOpen_domain.inter (E_poly.domain_open _ _)
            have hagree : ∀ (u : List (ComplexDerivativeSlot (n + k))), ∀ w ∈ D_room,
                (E_poly.raw sign ⟨j.castSucc, α₀⟩).jet u w = E_scoped.1.jet u w :=
              fun u w hw_room =>
                liftedEvaluation_jet_agree_fun hfun (E_poly.raw sign ⟨j.castSucc, α₀⟩) E_scoped.1
                  hElift rfl w hw_room.2 hw_room u
            have hdef_eq : liftedDefect ((PacketAtom.raw s_atom α).evaluation E_poly)
                word direction z = liftedDefect E_scoped.1 word direction z := by
              rw [hs_eq, hα_eq]
              exact liftedDefect_congr_on_open (E_poly.raw sign ⟨j.castSucc, α₀⟩) E_scoped.1
                opened hzD hagree word direction
            rw [hdef_eq, polyChainFactors_exact A.toPacketTuple sign j (A_base.test i)
              L P E_in hL_in opened Set.inter_subset_left direction z hzD p α₀ hα₀ word,
              fin_sum_get_eq_list_sum L_b (fun b => b.source.value z)]
            dsimp only [L_b, bundledFor]
            refine (listFlatMapMem_map_sum _ _
              (fun b : BundledPolySource A.toPacketTuple A.evaluationMap p h_src
                A_base E_base B_base i sign j H
                (lam * p_min) (C_max * Real.exp c_mult) joinReserve => b.source.value z)
              (fun t => chainValue A.toPacketTuple sign j (A_base.test i) P E_in t direction z)
              ?_).symm
            intro t ht
            let ha_in : RequestedSourceObject (R_src.overlay Q) sign j
                (PacketAtom.raw sign ⟨j.castSucc, t.label⟩ : PacketAtom (A.core t.inputIdx)) :=
              Or.inl ⟨t.label, rfl, polyPrefixRequested A.toPacketTuple p hα₀_mem t.label t.memP⟩
            let hw_in : t.subword ∈ (R_src.overlay Q).derivatives :=
              hQ hw t.subword (polyChainFactors_provenance A.toPacketTuple sign j
                (A_base.test i) L P E_in hL_in p α₀ hα₀ word t ht).2.1
            let S_in := (Bin t.inputIdx).sources i sign j
              (PacketAtom.raw sign ⟨j.castSucc, t.label⟩) ha_in t.subword hw_in direction
            have inputPoint : z ∈ ((A_base.test i).weaken (h_ov_e t.inputIdx)).sourceRegion
                (Bin t.inputIdx).threshold sign j
                (PacketAtom.raw sign ⟨j.castSucc, t.label⟩ : PacketAtom (A.core t.inputIdx)) :=
              ⟨⟨hz.1.1, hz.1.2.1, hready_in t.inputIdx i z.re hz.1.2.2⟩,
                mainDemandAt_same_backstep (A_base.test i) (h_ov_e t.inputIdx) rfl
                  (polyOperandDemand A p use t.label t.memP)⟩
            rw [finList_map_sum]
            refine (Finset.sum_congr rfl fun q_in _ =>
              mkBundledPolySource_value A.toPacketTuple A.evaluationMap p h_src A_base E_base B_base
                (h_ov_e t.inputIdx) (hout t.inputIdx) hready_base
                (PacketAtom.raw sign ⟨j.castSucc, t.label⟩) ha_in t.subword hw_in direction q_in
                (mask i sign j α₀ t.coef) lam p_min c_mult C_max joinReserve
                hlam_pos hlam_lt hp_pos hp_base (hp_in t.inputIdx) (hC_in t.inputIdx)
                hres_base (hres_in t.inputIdx) _ inputPoint).trans ?_
            rw [← Finset.mul_sum,
              ← S_in.exact_sum z inputPoint, show mask i sign j α₀ t.coef z = t.coef z from if_pos use]
            rfl
          root_count := fun hj0 => by
            dsimp only [L_b, bundledFor]
            refine Nat.eq_zero_of_le_zero ((listFlatMapMem_length_le _ _ 0 (fun t ht => ?_)).trans
              (by simp))
            rw [finList_length]
            exact le_of_eq (((Bin t.inputIdx).sources i sign j _ _ t.subword _ direction).root_count hj0) }
      rawSourceCount := rawSourceCount
      rawSource_count := fun i sign j s_atom α ha word hw direction => by
        dsimp only [bundledFor, rawSourceCount]
        have hraw := polyOutRequested_raw A.toPacketTuple p ha
        have hα₀_mem : R.RequestedMainLabel sign ⟨j.castSucc, hraw.choose⟩ := hraw.choose_spec.2.2
        have hNf_α₀ : polyMaxFiberCard A.toPacketTuple sign p j.castSucc hraw.choose ≤ Nf_nat :=
          polyMaxFiberCard_le_request A.toPacketTuple p (mem_polyGrowthLabels hα₀_mem)
        have hwK : word.length ≤ K_w := Finset.le_sup hw
        refine (listFlatMapMem_length_le _ _ S_max (fun t ht => ?_)).trans
          (Nat.mul_le_mul_right S_max
            (polyChainFactors_length_le A.toPacketTuple sign j (A_base.test i)
              _ _ _ _ Nf_nat K_w p hraw.choose _ hNf_α₀ word hwK))
        rw [finList_length]
        exact ((Bin t.inputIdx).source_count _ _ _ _ _ _ _ _).trans
          (Finset.le_sup (f := fun e : Fin s => (Bin e).sourceCount) (Finset.mem_univ t.inputIdx))
      rawSourcePrecision := rawSourcePrecision
      rawSourcePrecision_positive := mul_pos hlam_pos hp_pos
      rawSource_precision := fun i sign j s_atom α ha word hw direction q =>
        ((bundledFor i sign j s_atom α ha word hw direction).get q).precision_le
      rawSource_cost_lower := fun i sign j s_atom α ha word hw direction q =>
        ((bundledFor i sign j s_atom α ha word hw direction).get q).costLower_le
      prefactorBound := prefactorBound
      rawSource_prefactor := fun i sign j s_atom α ha word hw direction q =>
        ((bundledFor i sign j s_atom α ha word hw direction).get q).prefactor_le
      joinReserve := joinReserve
      joinReserve_base := hres_base
      joinReserve_lt_one := hres_lt_one
      rawSource_losses := hraw_losses
      rawSource_base := fun i sign j s_atom α ha word hw direction q =>
        ((bundledFor i sign j s_atom α ha word hw direction).get q).base_cutoff
      rawSource_join_base := fun i sign j s_atom α ha word hw direction q =>
        ((bundledFor i sign j s_atom α ha word hw direction).get q).base_join }⟩

end Leaves

#print axioms polyRawSources_exists

end Hilbert16.PacketCalculus
