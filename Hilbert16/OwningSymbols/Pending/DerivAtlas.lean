import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.RawCoefficientFamily
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.DerivDefs
import Hilbert16.OwningSymbols.LiftedConstants
import Hilbert16.OwningSymbols.PrefixLabels
import Hilbert16.PacketCalculus.ArithmeticCore
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketCalculus.LocalExponentSupport
import Hilbert16.PacketCalculus.OrdinaryArithmetic
import Hilbert16.PacketCalculus.RawPrefixFibers
import Hilbert16.PacketCalculus.RawProductCoefficients
import Hilbert16.PacketCalculus.RawProductFunctions
import Hilbert16.PacketCalculus.RawProductTree
import Hilbert16.Retest.ArrayAlgebra
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-!
# The derivative atlas of a tail

Source: 04-calculus.tex:245–268,356–402.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.Retest
open Set Filter ContinuousLinearMap ComplexOrdinaryGerm Classical
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Ordinary coordinates inside an ordinary-plus-free point. -/
private def ordProj (n k : ℕ) : ComplexSpace (n + k) →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j : Fin n =>
    ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd k j)

private theorem ordProj_apply (n k : ℕ) (x : ComplexSpace (n + k)) :
    ordProj n k x = fun j => x (Fin.castAdd k j) := by
  ext j
  rfl

private theorem ordProj_castAdd (i : Fin n) (v : ℂ) :
    ordProj n k (Pi.single (Fin.castAdd k i) v) = Pi.single i v := by
  ext t
  by_cases ht : t = i
  · subst ht
    simp [ordProj]
  · have hne : Fin.castAdd k t ≠ Fin.castAdd k i :=
      (Fin.castAdd_injective n k).ne ht
    simp [ordProj, Pi.single_eq_of_ne hne, ht]

private theorem ordProj_free {j : Fin (n + k)} (hj : ¬ j.val < n) (v : ℂ) :
    ordProj n k (Pi.single j v) = 0 := by
  ext i
  have hne : Fin.castAdd k i ≠ j := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd] at hv
    exact hj (hv.symm ▸ i.isLt)
  simp [ordProj, Pi.single_eq_of_ne hne, Pi.zero_apply]

private theorem complexJet_eqOn {d : ℕ} {f g : ComplexSpace d → ℂ} {U : Set (ComplexSpace d)}
    (hU : IsOpen U) (hfg : EqOn f g U) (slot : ComplexDerivativeSlot d)
    {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet [slot] f x = complexIndependentJet [slot] g x := by
  have heq : f =ᶠ[𝓝 x] g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hfg hy
  have hder : fderiv ℝ f x = fderiv ℝ g x := heq.fderiv_eq
  simp only [complexIndependentJet, hder]

private theorem complexJet_const_zero {d : ℕ} (slot : ComplexDerivativeSlot d)
    (x : ComplexSpace d) :
    complexIndependentJet [slot] (fun _ : ComplexSpace d => (0 : ℂ)) x = 0 := by
  simp only [complexIndependentJet, fderiv_const_apply, ContinuousLinearMap.zero_apply]

/-- A real-linear derivative of a holomorphic function stays holomorphic. -/
private theorem fderiv_direction_analytic {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hf : AnalyticOnNhd ℂ f U) (v : ComplexSpace d) :
    AnalyticOnNhd ℂ (fun x => fderiv ℝ f x v) U := by
  intro x hx
  have hC : AnalyticOnNhd ℂ ((apply ℂ ℂ v) ∘ fderiv ℂ f) U :=
    (apply ℂ ℂ v).comp_analyticOnNhd hf.fderiv
  have hfun : (fun z => fderiv ℂ f z v) = (apply ℂ ℂ v) ∘ fderiv ℂ f := rfl
  have hEq : (fun z => fderiv ℝ f z v) =ᶠ[𝓝 x] fun z => fderiv ℂ f z v := by
    filter_upwards [(hf x hx).eventually_analyticAt] with z hz
    have hd : DifferentiableAt ℂ f z := hz.differentiableAt
    rw [hd.fderiv_restrictScalars ℝ, coe_restrictScalars']
  exact (show AnalyticAt ℂ (fun z => fderiv ℂ f z v) x from
    hfun ▸ hC x hx).congr hEq.symm

private theorem add_shift_cancel {d : ℕ} (x y z : ComplexSpace d) :
    z + (y - x) - y = z - x := by
  ext i
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [add_sub_assoc, sub_right_comm, sub_self, zero_sub, ← sub_eq_add_neg]

private theorem add_sub_shift {d : ℕ} (x y : ComplexSpace d) :
    x + (y - x) = y := by
  ext i
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [add_comm, sub_add_cancel]

/-- A jet that ignores discarded free coordinates still ignores them. -/
private theorem complexJet_invariant {f : ComplexSpace (n + k) → ℂ}
    {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U) (node : Fin k → ℕ) (depth : ℕ)
    (hbase : ∀ x y, x ∈ U → y ∈ U →
      (∀ j : Fin n, x (Fin.castAdd k j) = y (Fin.castAdd k j)) →
      (∀ j : Fin k, depth ≤ node j → x (Fin.natAdd n j) = y (Fin.natAdd n j)) →
      f x = f y)
    (word : List (ComplexDerivativeSlot (n + k))) :
    ∀ x y, x ∈ U → y ∈ U →
      (∀ j : Fin n, x (Fin.castAdd k j) = y (Fin.castAdd k j)) →
      (∀ j : Fin k, depth ≤ node j → x (Fin.natAdd n j) = y (Fin.natAdd n j)) →
      complexIndependentJet word f x = complexIndependentJet word f y := by
  induction word with
  | nil => simpa [complexIndependentJet] using hbase
  | cons slot rest ih =>
      intro x y hx hy hordinary hfree
      obtain ⟨εx, hεx, hbx⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨εy, hεy, hby⟩ := Metric.isOpen_iff.mp hU y hy
      have hδ : 0 < min εx εy := lt_min hεx hεy
      let g := complexIndependentJet rest f
      have hsmooth : ContDiffOn ℝ (⊤ : ℕ∞) g U := independentJet_smooth hU hf rest
      have hEq : g =ᶠ[𝓝 x] (g ∘ fun z => z + (y - x)) := by
        filter_upwards [Metric.ball_mem_nhds x hδ] with z hz
        have hzU : z ∈ U := hbx (Metric.ball_subset_ball (min_le_left εx εy) hz)
        have hzball : z + (y - x) ∈ Metric.ball y (min εx εy) := by
          rw [Metric.mem_ball] at hz ⊢
          have hsub : z + (y - x) - y = z - x := add_shift_cancel x y z
          rw [dist_eq_norm, hsub, ← dist_eq_norm]
          exact hz
        have hzU' : z + (y - x) ∈ U :=
          hby (Metric.ball_subset_ball (min_le_right εx εy) hzball)
        have hkeep : ∀ j : Fin n,
            z (Fin.castAdd k j) = (z + (y - x)) (Fin.castAdd k j) := by
          intro j
          simp only [Pi.add_apply, Pi.sub_apply, hordinary j, sub_self, add_zero]
        have hkeepf : ∀ j : Fin k, depth ≤ node j →
            z (Fin.natAdd n j) = (z + (y - x)) (Fin.natAdd n j) := by
          intro j hj
          simp only [Pi.add_apply, Pi.sub_apply, hfree j hj, sub_self, add_zero]
        exact ih z (z + (y - x)) hzU hzU' hkeep hkeepf
      have hdx : DifferentiableAt ℝ g y :=
        ((hsmooth.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide))
      have hpoint : x + (y - x) = y := add_sub_shift x y
      have hT : HasFDerivAt (fun z => z + (y - x))
          (ContinuousLinearMap.id ℝ (ComplexSpace (n + k))) x := by
        simpa using (hasFDerivAt_id (𝕜 := ℝ) x).add
          (hasFDerivAt_const (𝕜 := ℝ) (y - x) x)
      have hgy : HasFDerivAt g (fderiv ℝ g (x + (y - x))) (x + (y - x)) :=
        hpoint.symm ▸ hdx.hasFDerivAt
      have hcomp := (hgy.comp x hT).fderiv
      have hder : fderiv ℝ g x = fderiv ℝ g y := by
        rw [hEq.fderiv_eq, hcomp, ContinuousLinearMap.comp_id, hpoint]
      simp only [complexIndependentJet]
      exact congrArg (fun L : ComplexSpace (n + k) →L[ℝ] ℂ =>
        L (Pi.single slot.1 (if slot.2 then Complex.I else 1))) hder

private theorem jet_independent {g : LiftedFunction Tag (n + k)}
    (word : List (ComplexDerivativeSlot (n + k))) {node : Fin k → ℕ} {depth : ℕ}
    (h : g.IndependentBefore node depth) :
    (liftedIndependentJet g word).IndependentBefore node depth := by
  intro r x y hx hy hordinary hfree
  exact complexJet_invariant (g.domain_open r) (g.smooth r) node depth
    (fun x y hx hy hordinary hfree => h r x y hx hy hordinary hfree)
    word x y hx hy hordinary hfree

private theorem lifted_value_eq {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    (r : g.Representative) (x : ComplexSpace d) :
    g.value r x = g'.value (h ▸ r) x := by
  subst h
  rfl

private theorem lifted_mem_eq {d : ℕ} {g g' : LiftedFunction Tag d} (h : g = g')
    {r : g.Representative} {x : ComplexSpace d} (hx : x ∈ g.domain r) :
    x ∈ g'.domain (h ▸ r) := by
  subst h
  exact hx

private theorem mul_independent {f g : LiftedFunction Tag (n + k)}
    {node : Fin k → ℕ} {depth : ℕ}
    (hf : f.IndependentBefore node depth) (hg : g.IndependentBefore node depth) :
    (liftedMul f g).IndependentBefore node depth := by
  intro r x y hx hy hordinary hfree
  change f.value r.repF x * g.value r.repG x = f.value r.repF y * g.value r.repG y
  rw [hf r.repF x y hx.1 hy.1 hordinary hfree, hg r.repG x y hx.2 hy.2 hordinary hfree]

private theorem const_independent (c : ℂ) (α : PacketLabel m) :
    (liftedConstant Tag (n + k) c).IndependentBefore
      (fun l => (F.freeNode l).val) α.1.val := by
  intro _ _ _ _ _ _ _
  rfl

/-- The constant ordinary germ `c`, represented by the constant function. -/
private def constOC (c : ℂ) :
    OrdinaryCoefficient n b (ofFun (fun _ : Space n => c) analyticAt_const) where
  domain := Set.univ
  domain_open := isOpen_univ
  contains_germ := Set.mem_univ _
  value := fun _ => c
  analytic := analyticOnNhd_const
  coefficient_germ := rfl

/-- The zero ordinary coefficient, with value identically zero. -/
private def zeroOC : OrdinaryCoefficient n b (0 : ComplexOrdinaryGerm b) where
  domain := Set.univ
  domain_open := isOpen_univ
  contains_germ := Set.mem_univ _
  value := fun _ => 0
  analytic := analyticOnNhd_const
  coefficient_germ := rfl

private def slotScalar (slot : ComplexDerivativeSlot (n + k)) : ℂ :=
  if slot.2 then Complex.I else 1

/-- Pointwise value of an ordinary slot derivative. A free slot contributes zero. -/
private def slotCoeffValue (slot : ComplexDerivativeSlot (n + k))
    (ψ : ComplexSpace n → ℂ) : ComplexSpace n → ℂ :=
  if h : slot.1.val < n then
    fun x => slotScalar slot * fderiv ℝ ψ x (Pi.single ⟨slot.1.val, h⟩ (1 : ℂ))
  else
    fun _ => 0

private theorem slotCoeffValue_analytic (slot : ComplexDerivativeSlot (n + k))
    {ψ : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)} (hψ : AnalyticOnNhd ℂ ψ U) :
    AnalyticOnNhd ℂ (slotCoeffValue slot ψ) U := by
  by_cases h : slot.1.val < n
  · have hfun : slotCoeffValue slot ψ =
        fun x => slotScalar slot *
          fderiv ℝ ψ x (Pi.single ⟨slot.1.val, h⟩ (1 : ℂ)) := by
      funext x
      simp only [slotCoeffValue, h, dite_true]
    rw [hfun]
    exact (analyticOnNhd_const (v := slotScalar slot)).mul
      (fderiv_direction_analytic hψ _)
  · have hfun : slotCoeffValue slot ψ = fun _ => 0 := by
      funext x
      simp only [slotCoeffValue, h, dite_false]
    rw [hfun]
    exact analyticOnNhd_const

private theorem slotJet_proj (slot : ComplexDerivativeSlot (n + k))
    {ψ : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)}
    (hU : IsOpen U) (hψ : AnalyticOnNhd ℂ ψ U) {x : ComplexSpace (n + k)}
    (hx : ordProj n k x ∈ U) :
    complexIndependentJet [slot] (ψ ∘ ordProj n k) x =
      slotCoeffValue slot ψ (ordProj n k x) := by
  let proj := ordProj n k
  have hcd : ContDiffOn ℝ ⊤ ψ U :=
    (hψ.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
  have hdiff : DifferentiableAt ℝ ψ (proj x) :=
    (hcd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by decide)
  have hchain := (hdiff.hasFDerivAt.comp x proj.hasFDerivAt).fderiv
  have happ : ∀ v : ℂ,
      fderiv ℝ (ψ ∘ proj) x (Pi.single slot.1 v) =
        fderiv ℝ ψ (proj x) (proj (Pi.single slot.1 v)) := by
    intro v
    rw [hchain, comp_apply]
  have hhead : complexIndependentJet [slot] (ψ ∘ proj) x =
      fderiv ℝ (ψ ∘ proj) x (Pi.single slot.1 (slotScalar slot)) := by
    simp only [complexIndependentJet, slotScalar]
  rw [hhead, happ]
  by_cases h : slot.1.val < n
  · let i : Fin n := ⟨slot.1.val, h⟩
    have hidx : slot.1 = Fin.castAdd k i := by
      apply Fin.ext
      simp only [Fin.val_castAdd, i]
    have hproj : proj (Pi.single slot.1 (slotScalar slot)) =
        Pi.single i (slotScalar slot) := by
      rw [hidx]
      exact ordProj_castAdd i (slotScalar slot)
    rw [hproj]
    have hval : slotCoeffValue slot ψ (proj x) =
        slotScalar slot * fderiv ℝ ψ (proj x) (Pi.single i (1 : ℂ)) := by
      simp only [slotCoeffValue, h, dite_true, i]
    rw [hval]
    by_cases himag : slot.2
    · have hI : slotScalar slot = Complex.I := by simp [slotScalar, himag]
      rw [hI]
      have hy : proj x ∈ U := hx
      have hd : DifferentiableAt ℂ ψ (proj x) := (hψ _ hy).differentiableAt
      have hsmul : Pi.single i Complex.I = Complex.I • Pi.single i (1 : ℂ) := by
        ext t
        by_cases ht : t = i
        · simp [ht, Pi.single_eq_same]
        · simp [ht, Pi.single_eq_of_ne ht]
      have hR : fderiv ℝ ψ (proj x) = (fderiv ℂ ψ (proj x)).restrictScalars ℝ :=
        hd.fderiv_restrictScalars ℝ
      rw [hR, coe_restrictScalars', hsmul, map_smul]
      have h1 : fderiv ℂ ψ (proj x) (Pi.single i (1 : ℂ)) =
          fderiv ℝ ψ (proj x) (Pi.single i (1 : ℂ)) := by
        rw [hR, coe_restrictScalars']
      rw [h1]
      exact smul_eq_mul _ _
    · have h1s : slotScalar slot = 1 := by simp [slotScalar, himag]
      rw [h1s, one_mul]
  · have hproj : proj (Pi.single slot.1 (slotScalar slot)) = 0 := ordProj_free h _
    rw [hproj, map_zero]
    simp only [slotCoeffValue, h, dite_false]

private def realEmb (n : ℕ) : Space n →L[ℝ] ComplexSpace n :=
  ContinuousLinearMap.pi fun j =>
    (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (ContinuousLinearMap.proj j)

private theorem realEmb_apply (n : ℕ) (t : Space n) :
    realEmb n t = fun j => (t j : ℂ) := by
  ext j
  rfl

private theorem realEmb_single (i : Fin n) :
    realEmb n (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℂ) := by
  ext t
  by_cases ht : t = i
  · subst ht
    simp [realEmb, Pi.single_eq_same, Complex.ofRealCLM_apply]
  · simp [realEmb, Pi.single_eq_of_ne ht, Complex.ofRealCLM_apply]

private theorem slotOrdinary_germ (slot : ComplexDerivativeSlot (n + k))
    {c : ComplexOrdinaryGerm b} (C : OrdinaryCoefficient n b c) :
    ((fun t : Space n => slotCoeffValue slot C.value (fun j => (t j : ℂ))) :
        Germ (𝓝 b) ℂ) = (coefficientSlotDerivative slot c).val := by
  by_cases h : slot.1.val < n
  · let i : Fin n := ⟨slot.1.val, h⟩
    let emb := realEmb n
    have hembeq : ∀ t, emb t = fun j => (t j : ℂ) := realEmb_apply n
    have hψ : AnalyticAt ℂ C.value (emb b) := by
      rw [hembeq]
      exact C.analytic _ C.contains_germ
    have hgan : AnalyticAt ℝ (C.value ∘ emb) b :=
      (hψ.restrictScalars (𝕜 := ℝ)).compContinuousLinearMap
    have hsub : c = ofFun (C.value ∘ emb) hgan := by
      apply Subtype.ext
      rw [← C.coefficient_germ]
      apply Germ.coe_eq.mpr
      filter_upwards with t
      rw [Function.comp_apply, hembeq t]
    have hb : emb b ∈ C.domain := by
      rw [hembeq]
      exact C.contains_germ
    have hpre : emb ⁻¹' C.domain ∈ 𝓝 b :=
      emb.continuous.tendsto b (C.domain_open.mem_nhds hb)
    have hcd : ContDiffOn ℝ ⊤ C.value C.domain :=
      (C.analytic.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace
    have hder : (directionalDerivative (Pi.single i (1 : ℝ)) c).val =
        ((fun t => fderiv ℝ (C.value ∘ emb) t (Pi.single i (1 : ℝ))) : Germ (𝓝 b) ℂ) :=
      (congrArg (fun g : ComplexOrdinaryGerm b =>
          (directionalDerivative (Pi.single i (1 : ℝ)) g).val) hsub).trans
        (directionalDerivative_ofFun (Pi.single i (1 : ℝ)) (C.value ∘ emb) hgan)
    have hκ : coefficientSlotDerivative slot c =
        ofFun (fun _ : Space n => slotScalar slot) analyticAt_const *
          directionalDerivative (Pi.single i (1 : ℝ)) c := by
      simp only [coefficientSlotDerivative, h, dite_true, slotScalar, i]
    rw [hκ, Subring.coe_mul]
    have hconst : ((ofFun (fun _ : Space n => slotScalar slot) analyticAt_const).val) =
        ((fun _ : Space n => slotScalar slot) : Germ (𝓝 b) ℂ) := rfl
    rw [hconst, hder]
    apply Germ.coe_eq.mpr
    filter_upwards [hpre] with t ht
    have hdiff : DifferentiableAt ℝ C.value (emb t) :=
      ((hcd.contDiffAt (C.domain_open.mem_nhds ht)).differentiableAt (by decide))
    have hchain := (hdiff.hasFDerivAt.comp t emb.hasFDerivAt).fderiv
    have hfun : slotCoeffValue slot C.value (fun j => (t j : ℂ)) =
        slotScalar slot * fderiv ℝ C.value (emb t) (Pi.single i (1 : ℂ)) := by
      rw [← hembeq t]
      simp only [slotCoeffValue, h, dite_true, i]
    rw [hfun, hchain, comp_apply, realEmb_single i]
  · have hzero : coefficientSlotDerivative slot c = 0 := by
      simp only [coefficientSlotDerivative, h, dite_false]
    rw [hzero, ZeroMemClass.coe_zero]
    have hfun : (fun t : Space n => slotCoeffValue slot C.value (fun j => (t j : ℂ))) =
        fun _ => (0 : ℂ) := by
      funext t
      simp only [slotCoeffValue, h, dite_false]
    rw [hfun]
    exact Germ.coe_zero

/-- The ordinary coefficient of one independent slot derivative. -/
private def slotOrdinary (slot : ComplexDerivativeSlot (n + k))
    {c : ComplexOrdinaryGerm b} (C : OrdinaryCoefficient n b c) :
    OrdinaryCoefficient n b (coefficientSlotDerivative slot c) where
  domain := C.domain
  domain_open := C.domain_open
  contains_germ := C.contains_germ
  value := slotCoeffValue slot C.value
  analytic := slotCoeffValue_analytic slot C.analytic
  coefficient_germ := slotOrdinary_germ slot C

private theorem symAtlas_pos {C : PacketCore Tag F n b} {p : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} (V : PacketAtlas Tag F n b)
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) {q : Fin m}
    (hq : p ≤ q) : symAtlas V σ q = (σ q hq).atlas := by
  simp only [symAtlas]
  rw [dif_pos hq]

private def derivTermArray {C : PacketCore Tag F n b} {p : Fin m}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (sign : Bool)
    (q : Fin m) : CoefficientArray m (ComplexOrdinaryGerm b) :=
  if h : p ≤ q then
    exponentWeightArray q (V.tree.array sign) * ((σ q h).atlas.tree.array sign)
  else 0

private def derivCoeffArray {C : PacketCore Tag F n b} {p : Fin m}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (sign : Bool) :
    CoefficientArray m (ComplexOrdinaryGerm b) :=
  slotDerivativeArray slot (V.tree.array sign) + ∑ q, derivTermArray V slot σ sign q

private theorem coeff_finset_sum {ι : Type} (s : Finset ι)
    (f : ι → CoefficientArray m (ComplexOrdinaryGerm b)) (g : FlagExponent m) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  have hs := map_sum
    (CoefficientArray.toHahnSeriesHom (n := m) (R := ComplexOrdinaryGerm b)) f s
  have h := congrArg
    (fun t : HahnSeries (FlagExponent m) (ComplexOrdinaryGerm b) => t.coeff g) hs
  rw [CoefficientArray.toHahnSeriesHom_apply, HahnSeries.coeff_sum g] at h
  simp only [CoefficientArray.toHahnSeriesHom_apply] at h
  exact h

private theorem derivCoeff_point {C : PacketCore Tag F n b} {p : Fin m}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (sign : Bool)
    (g : FlagExponent m) :
    (derivCoeffArray V slot σ sign).coeff g =
      (slotDerivativeArray slot (V.tree.array sign)).coeff g +
        ∑ q, (derivTermArray V slot σ sign q).coeff g := by
  simp only [derivCoeffArray, CoefficientArray.coeff_add, Pi.add_apply]
  rw [coeff_finset_sum]

private theorem tailCoeff_of_weight (A : CoefficientArray m (ComplexOrdinaryGerm b))
    (q : Fin m) (g : FlagExponent m) (hg : (exponentWeightArray q A).coeff g ≠ 0) :
    A.coeff g ≠ 0 := by
  intro h0
  exact hg (by simp only [exponentWeightArray, h0, mul_zero])

private theorem tail_zero_off (V : PacketAtlas Tag F n b) {p : Fin m} (π : Space p.val)
    (hpre : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    (sign : Bool) (lam : Space m) (hnot : ¬ UnderPrefix p π ⟨Fin.last m, lam⟩) :
    (V.tree.array sign).coeff (exponentOfCoordinates m lam) = 0 := by
  by_contra hnz
  apply hnot
  refine ⟨Nat.le_of_lt p.isLt, ?_⟩
  intro j
  have hcoord := hpre sign (exponentOfCoordinates m lam) hnz
    ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt p.isLt)⟩ j.isLt
  rw [congrFun (exponentCoordinates_ofCoordinates m lam)
    ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt p.isLt)⟩] at hcoord
  have hπ : (⟨j.val, j.isLt⟩ : Fin p.val) = j := Fin.ext rfl
  rw [hπ] at hcoord
  exact hcoord

private theorem symbol_zero_off {C : PacketCore Tag F n b} {p : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} (V : PacketAtlas Tag F n b)
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) {q : Fin m}
    (hq : p ≤ q) (sign : Bool) (μ : Space m)
    (hnot : ¬ UnderPrefix q (0 : Space q.val) ⟨Fin.last m, μ⟩) :
    ((symAtlas V σ q).tree.array sign).coeff (exponentOfCoordinates m μ) = 0 := by
  rw [symAtlas_pos V σ hq]
  by_contra hnz
  rcases (σ q hq).support sign (exponentOfCoordinates m μ) hnz with ⟨hbefore, _⟩
  apply hnot
  refine ⟨Nat.le_of_lt q.isLt, ?_⟩
  intro j
  have hidx : (⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt q.isLt)⟩ : Fin m) < q :=
    j.isLt
  have hz := hbefore _ hidx
  rw [congrFun (exponentCoordinates_ofCoordinates m μ) _] at hz
  simpa [Pi.zero_apply] using hz

/-- The weighted convolution is the raw fiber of the tail tree with the symbol tree. -/
private theorem weightedLeafCoefficient (V : PacketAtlas Tag F n b) (p q : Fin m)
    (π : Space p.val) (W : PacketAtlas Tag F n b) (sign : Bool) (ν : Space m) :
    ((exponentWeightArray q (V.tree.array sign)) * (W.tree.array sign)).coeff
        (exponentOfCoordinates m ν) =
      ∑ idx : RawProductIndex (weightFamily V p π q) (prefixFamily W q 0)
          sign (Fin.last m) ν,
        (exponentWeightArray q (V.tree.array sign)).coeff
            (exponentOfCoordinates m idx.val.1) *
          (W.tree.array sign).coeff (exponentOfCoordinates m idx.val.2) := by
  classical
  rw [CoefficientArray.coeff_mul]
  have hraw := Finset.sum_coe_sort
      (rawProductFiberFinset (weightFamily V p π q) (prefixFamily W q 0) sign (Fin.last m) ν)
      (fun pr : Space m × Space m =>
        (exponentWeightArray q (V.tree.array sign)).coeff (exponentOfCoordinates m pr.1) *
          (W.tree.array sign).coeff (exponentOfCoordinates m pr.2))
  refine Eq.trans ?_ hraw.symm
  apply Finset.sum_bij_ne_zero
      (fun pr _ _ => (exponentCoordinates m pr.1, exponentCoordinates m pr.2))
  · intro pr hp _
    obtain ⟨hleft, hright, hsum⟩ := Finset.mem_antidiagonal.mp hp
    apply (finite_rawPrefixProductFiber V.tree W.tree sign le_rfl ν).mem_toFinset.mpr
    refine ⟨nonzero_leaf_reachable V.tree sign pr.1 ?_,
      nonzero_leaf_reachable W.tree sign pr.2 hright, ?_⟩
    · intro hzero
      apply hleft
      simp only [CoefficientArray.toHahnSeries, exponentWeightArray, hzero, mul_zero]
    · funext i
      have h := congrFun (congrArg (exponentCoordinates m) hsum) i
      simpa only [coordinates_add, exponentCoordinates_ofCoordinates, Pi.add_apply] using h
  · intro pr _ _ qr _ _ heq
    apply Prod.ext
    · exact (exponentCoordinateEquiv m).symm.injective (congrArg Prod.fst heq)
    · exact (exponentCoordinateEquiv m).symm.injective (congrArg Prod.snd heq)
  · intro pr hp hpn
    have hp' := (finite_rawPrefixProductFiber V.tree W.tree sign le_rfl ν).mem_toFinset.mp hp
    refine ⟨(exponentOfCoordinates m pr.1, exponentOfCoordinates m pr.2), ?_, hpn, ?_⟩
    · apply Finset.mem_antidiagonal.mpr
      refine ⟨left_ne_zero_of_mul hpn, right_ne_zero_of_mul hpn, ?_⟩
      rw [← exponentOfCoordinates_add, hp'.2.2]
    · exact Prod.ext (exponentCoordinates_ofCoordinates m pr.1)
        (exponentCoordinates_ofCoordinates m pr.2)
  · intro _ _ _
    simp only [exponentOfCoordinates_coordinates]

private def mixedFold (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (sign : Bool) (L : List (Fin m)) (d : Fin (m + 1))
    (μ : Space d.val) : LiftedFunction Tag (n + k) :=
  L.foldr (fun q acc => liftedAdd
      (liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0) sign d μ) acc)
    (liftedConstant Tag (n + k) 0)

private theorem mixedRaw_eq (V : PacketAtlas Tag F n b) (S : Fin m → PacketAtlas Tag F n b)
    (p : Fin m) (π : Space p.val) (sign : Bool) (α : PacketLabel m) :
    mixedRaw V S p π sign α =
      mixedFold V S p π sign
        ((bandsFrom p).toList.filter fun q => q.val < α.1.val) α.1 α.2 := rfl

private theorem bands_filter_leaf (p : Fin m) (ν : Space m) :
    ((bandsFrom p).toList.filter fun q => q.val < (PacketLabel.leaf m ν).1.val) =
      (bandsFrom p).toList := by
  apply List.filter_eq_self.mpr
  intro q _
  refine decide_eq_true ?_
  simp only [PacketLabel.leaf]
  exact q.isLt

private theorem weight_independent (V : PacketAtlas Tag F n b) (p q : Fin m)
    (π : Space p.val) (sign : Bool) (α : PacketLabel m) :
    ((weightFamily V p π q).raw sign α).IndependentBefore
      (fun l => (F.freeNode l).val) α.1.val := by
  classical
  by_cases h : q.val < α.1.val ∧ UnderPrefix p π α
  · have heq : (weightFamily V p π q).raw sign α =
        liftedMul (liftedConstant Tag (n + k) ((α.2 ⟨q.val, h.1⟩ : ℝ) : ℂ))
          (V.raw sign α) := by
      simp only [weightFamily]
      rw [dif_pos h]
    rw [heq]
    exact mul_independent (const_independent ((α.2 ⟨q.val, h.1⟩ : ℝ) : ℂ) α)
      (V.raw_independent sign α)
  · have heq : (weightFamily V p π q).raw sign α = liftedConstant Tag (n + k) 0 := by
      simp only [weightFamily]
      rw [dif_neg h]
    rw [heq]
    exact const_independent 0 α

private theorem prefix_independent (W : PacketAtlas Tag F n b) (q : Fin m)
    (sign : Bool) (α : PacketLabel m) :
    ((prefixFamily W q 0).raw sign α).IndependentBefore
      (fun l => (F.freeNode l).val) α.1.val := by
  classical
  by_cases h : UnderPrefix q (0 : Space q.val) α
  · have heq : (prefixFamily W q 0).raw sign α = W.raw sign α := by
      simp only [prefixFamily]
      rw [if_pos h]
    rw [heq]
    exact W.raw_independent sign α
  · have heq : (prefixFamily W q 0).raw sign α = liftedConstant Tag (n + k) 0 := by
      simp only [prefixFamily]
      rw [if_neg h]
    rw [heq]
    exact const_independent 0 α

private theorem mixedFold_independent (V : PacketAtlas Tag F n b)
    (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) (sign : Bool)
    (L : List (Fin m)) (d : Fin (m + 1)) (μ : Space d.val) :
    (mixedFold V S p π sign L d μ).IndependentBefore
      (fun l => (F.freeNode l).val) d.val := by
  induction L with
  | nil =>
    simpa [mixedFold, liftedConstant] using const_independent (0 : ℂ) ⟨d, μ⟩
  | cons q L ih =>
    simpa [mixedFold, List.foldr] using liftedAdd_independent
      (liftedRawProduct_independent (weightFamily V p π q) (prefixFamily (S q) q 0)
        sign d μ (fun l => (F.freeNode l).val)
        (fun idx => weight_independent V p q π sign ⟨d, idx.val.1⟩)
        (fun idx => prefix_independent (S q) q sign ⟨d, idx.val.2⟩))
      ih

/-- The slot term is independent in both reachability cases: the jet of the raw on a
reachable prefix, and the zero constant otherwise. -/
private theorem derivSlotTerm_independent (V : PacketAtlas Tag F n b)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) (α : PacketLabel m) :
    (derivSlotTerm V slot sign α).IndependentBefore
      (fun l => (F.freeNode l).val) α.1.val := by
  classical
  unfold derivSlotTerm
  split_ifs with hr
  · exact jet_independent [slot] (V.raw_independent sign α)
  · exact const_independent 0 α

private theorem derivRaw_independent {C : PacketCore Tag F n b} {p : Fin m}
    {π : Space p.val} (V : PacketAtlas Tag F n b)
    (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (sign : Bool)
    (α : PacketLabel m) :
    (derivRaw V (symAtlas V σ) p π slot sign α).IndependentBefore
      (fun l => (F.freeNode l).val) α.1.val := by
  -- Reachability cases: `derivRaw` now has `derivSlotTerm` (DerivDefs.lean); both cases of `derivSlotTerm` are independent (`jet_independent`, the constant: :179).
  classical
  by_cases h : α.1.val ≤ p.val
  · rw [derivRaw, if_pos h]
    exact derivSlotTerm_independent V slot sign α
  · rw [derivRaw, if_neg h]
    exact liftedAdd_independent (derivSlotTerm_independent V slot sign α)
      (by simpa [mixedRaw_eq] using
        (mixedFold_independent V (symAtlas V σ) p π sign
          ((bandsFrom p).toList.filter fun q => q.val < α.1.val) α.1 α.2))

private theorem derivChildren_left_finite {C : PacketCore Tag F n b} {p : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} (V : PacketAtlas Tag F n b)
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (sign : Bool)
    (j : Fin m) (α : Space j.val) (M : ℝ) :
    (derivChildren V (symAtlas V σ) p sign j α ∩ Set.Iic M).Finite := by
  simp only [derivChildren]
  rw [Set.union_inter_distrib_right, Set.iUnion₂_inter]
  apply Set.Finite.union
  · exact V.tree.children_left_finite sign j α M
  · refine Set.Finite.biUnion (bandsFrom p).finite_toSet ?_
    intro q hq
    exact (rawProductTree V.tree ((symAtlas V σ q).tree)).children_left_finite sign j α M

private theorem deriv_series {C : PacketCore Tag F n b} {p : Fin m}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (sign : Bool) :
    (derivCoeffArray V slot σ sign).toHahnSeries =
      (slotDerivativeArray slot (V.tree.array sign)).toHahnSeries +
        ∑ q : Fin m, if h : p ≤ q then
          (exponentWeightArray q (V.tree.array sign)).toHahnSeries *
            ((σ q h).atlas.tree.array sign).toHahnSeries
        else 0 := by
  rw [derivCoeffArray, CoefficientArray.toHahnSeries_add]
  apply congrArg fun t => (slotDerivativeArray slot (V.tree.array sign)).toHahnSeries + t
  have hs : (∑ q, derivTermArray V slot σ sign q).toHahnSeries =
      ∑ q, (derivTermArray V slot σ sign q).toHahnSeries := by
    simpa only [CoefficientArray.toHahnSeriesHom_apply] using
      map_sum (CoefficientArray.toHahnSeriesHom (n := m) (R := ComplexOrdinaryGerm b))
        (derivTermArray V slot σ sign) Finset.univ
  rw [hs]
  apply Finset.sum_congr rfl
  intro q _
  by_cases hq : p ≤ q
  · simp only [derivTermArray, dif_pos hq, CoefficientArray.toHahnSeries_mul]
  · simp only [derivTermArray, dif_neg hq, CoefficientArray.toHahnSeries_zero]

private theorem deriv_prefix {C : PacketCore Tag F n b} {p : Fin m} {π : Space p.val}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (hpre : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    (sign : Bool) (g : FlagExponent m) (hg : (derivCoeffArray V slot σ sign).coeff g ≠ 0)
    (j : Fin m) (hj : j.val < p.val) : exponentCoordinates m g j = π ⟨j.val, hj⟩ := by
  classical
  rw [derivCoeff_point] at hg
  by_cases hs : (slotDerivativeArray slot (V.tree.array sign)).coeff g = 0
  · have hrest : (∑ q, (derivTermArray V slot σ sign q).coeff g) ≠ 0 := by
      intro hz
      exact hg (by simp [hs, hz])
    have hex : ∃ q, (derivTermArray V slot σ sign q).coeff g ≠ 0 := by
      by_contra hall
      push_neg at hall
      exact hrest (Finset.sum_eq_zero fun q _ => hall q)
    obtain ⟨q, hqne⟩ := hex
    have hq : p ≤ q := by
      by_contra hnq
      exact hqne (by simp only [derivTermArray, dif_neg hnq, CoefficientArray.coeff_zero,
        Pi.zero_apply])
    rw [derivTermArray, dif_pos hq] at hqne
    obtain ⟨γ, hγ, δ, hδ, hsum⟩ := CoefficientArray.support_mul_subset
      (exponentWeightArray q (V.tree.array sign)) ((σ q hq).atlas.tree.array sign) hqne
    have hγV : (V.tree.array sign).coeff γ ≠ 0 := tailCoeff_of_weight _ q γ hγ
    have hpreγ := hpre sign γ hγV j hj
    have hjq : j < q := Nat.lt_of_lt_of_le hj hq
    have hδ0 := ((σ q hq).support sign δ hδ).1 j hjq
    have hcoords : exponentCoordinates m γ + exponentCoordinates m δ =
        exponentCoordinates m g := by
      funext i
      have h := congrFun (congrArg (exponentCoordinates m) hsum) i
      simpa only [coordinates_add, Pi.add_apply] using h
    rw [← congrFun hcoords j, Pi.add_apply, hpreγ, hδ0, add_zero]
  · have hV : (V.tree.array sign).coeff g ≠ 0 := by
      intro h0
      exact hs (by simp only [slotDerivativeArray, h0, coefficientSlotDerivative_zero])
    exact hpre sign g hV j hj

private theorem deriv_absent_leaf {C : PacketCore Tag F n b} {p : Fin m}
    {slot : ComplexDerivativeSlot (n + k)} (V : PacketAtlas Tag F n b)
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (sign : Bool)
    (ν : Space m) (j : Fin m)
    (habsent : ν j ∉ derivChildren V (symAtlas V σ) p sign j (PacketLabel.takePrefix ν j)) :
    (derivCoeffArray V slot σ sign).coeff (exponentOfCoordinates m ν) = 0 := by
  classical
  have hnotV : ν j ∉ V.tree.children sign j (PacketLabel.takePrefix ν j) := by
    intro hin
    exact habsent (Or.inl hin)
  have hslot : (slotDerivativeArray slot (V.tree.array sign)).coeff
      (exponentOfCoordinates m ν) = 0 := by
    have hzero := V.tree.absent_leaf sign ν j hnotV
    simp only [slotDerivativeArray, hzero, coefficientSlotDerivative_zero]
  have hterm : ∀ q, (derivTermArray V slot σ sign q).coeff
      (exponentOfCoordinates m ν) = 0 := by
    intro q
    by_cases hq : p ≤ q
    · rw [derivTermArray, dif_pos hq]
      by_contra hprod
      obtain ⟨γ, hγ, δ, hδ, hsum⟩ := CoefficientArray.support_mul_subset
        (exponentWeightArray q (V.tree.array sign))
        ((σ q hq).atlas.tree.array sign) hprod
      have hγV : (V.tree.array sign).coeff γ ≠ 0 := tailCoeff_of_weight _ q γ hγ
      have hcoords : exponentCoordinates m γ + exponentCoordinates m δ = ν := by
        funext i
        have h := congrFun (congrArg (exponentCoordinates m) hsum) i
        simpa only [coordinates_add, exponentCoordinates_ofCoordinates, Pi.add_apply] using h
      have hchild := rawProductChildren_of_reachable V.tree ((σ q hq).atlas.tree) sign
        (nonzero_leaf_reachable V.tree sign γ hγV)
        (nonzero_leaf_reachable ((σ q hq).atlas.tree) sign δ hδ) j
      have hsumj := congrFun hcoords j
      change exponentCoordinates m γ j + exponentCoordinates m δ j = ν j at hsumj
      rw [hcoords, hsumj] at hchild
      rw [← symAtlas_pos V σ hq] at hchild
      apply habsent
      refine Or.inr (Set.mem_iUnion₂.mpr ⟨q, ?_, ?_⟩)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
      · simpa [rawProductTree] using hchild
    · simp only [derivTermArray, dif_neg hq, CoefficientArray.coeff_zero, Pi.zero_apply]
  rw [derivCoeff_point, hslot, zero_add]
  exact Finset.sum_eq_zero fun q _ => hterm q

private theorem deriv_central_holomorphic (V : PacketAtlas Tag F n b)
    (slot : ComplexDerivativeSlot (n + k))
    (r : (liftedIndependentJet V.central [slot]).Representative) :
    AnalyticOnNhd ℂ ((liftedIndependentJet V.central [slot]).value r)
      ((liftedIndependentJet V.central [slot]).domain r) := by
  have hfun : (liftedIndependentJet V.central [slot]).value r =
      fun x => fderiv ℝ (V.central.value r) x (Pi.single slot.1 (slotScalar slot)) := by
    funext x
    simp only [liftedIndependentJet, complexIndependentJet, slotScalar]
  rw [hfun]
  simpa [liftedIndependentJet] using
    fderiv_direction_analytic (V.central_holomorphic r)
      (Pi.single slot.1 (slotScalar slot))

private theorem deriv_root_coverage {C : PacketCore Tag F n b} {p : Fin m}
    {π : Space p.val} (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (sign : Bool)
    (r : (derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.root m)).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ (derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.root m)).domain r) :
    Nonempty (RepresentativeAt (liftedIndependentJet V.central [slot])
      ((derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.root m)).tag r) x) := by
  have hle : (PacketLabel.root m).1.val ≤ p.val := by
    simp only [PacketLabel.root, Fin.val_zero]
    exact Nat.zero_le _
  -- The empty prefix of the root label is reachable, so its slot term is the slot jet.
  have hreach : reachableRawPrefix V.tree sign (Nat.lt_succ_iff.mp (PacketLabel.root m).1.isLt)
      (PacketLabel.root m).2 :=
    reachableRawPrefix_zero V.tree sign _
  have hraw : derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.root m) =
      liftedIndependentJet (V.raw sign (PacketLabel.root m)) [slot] := by
    rw [derivRaw, if_pos hle, derivSlotTerm, if_pos hreach]
  revert r hx
  rw [hraw]
  intro r hx
  obtain ⟨s⟩ := V.root_coverage sign r x hx
  exact ⟨jetRepresentativeAt s [slot]⟩

private theorem deriv_root_identity {C : PacketCore Tag F n b} {p : Fin m}
    {π : Space p.val} (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (sign : Bool) (lift : Tag)
    (x : ComplexSpace (n + k))
    (r : RepresentativeAt (derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.root m))
      lift x)
    (s : RepresentativeAt (liftedIndependentJet V.central [slot]) lift x) :
    r.value = s.value := by
  have hle : (PacketLabel.root m).1.val ≤ p.val := by
    simp only [PacketLabel.root, Fin.val_zero]
    exact Nat.zero_le _
  -- The root prefix is reachable, so the guard of `derivSlotTerm` selects the slot jet.
  have hreach : reachableRawPrefix V.tree sign
      (Nat.lt_succ_iff.mp (PacketLabel.root m).1.isLt) (PacketLabel.root m).2 :=
    reachableRawPrefix_zero V.tree sign _
  have hraw : derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.root m) =
      liftedIndependentJet (V.raw sign (PacketLabel.root m)) [slot] := by
    rw [derivRaw, if_pos hle, derivSlotTerm, if_pos hreach]
  revert r
  rw [hraw]
  intro r
  have hEq : EqOn ((V.raw sign (PacketLabel.root m)).value r.representative)
      (V.central.value s.representative)
      ((V.raw sign (PacketLabel.root m)).domain r.representative ∩
        V.central.domain s.representative) := by
    intro y hy
    exact V.root_identity sign lift y
      ⟨r.representative, hy.1, r.same_lift⟩ ⟨s.representative, hy.2, s.same_lift⟩
  have hopen : IsOpen ((V.raw sign (PacketLabel.root m)).domain r.representative ∩
      V.central.domain s.representative) :=
    ((V.raw sign (PacketLabel.root m)).domain_open r.representative).inter
      (V.central.domain_open s.representative)
  exact complexJet_eqOn hopen hEq slot ⟨r.contains, s.contains⟩

private theorem weight_germ (V : PacketAtlas Tag F n b) (q : Fin m) (sign : Bool)
    (lam : Space m) :
    (exponentWeightArray q (V.tree.array sign)).coeff (exponentOfCoordinates m lam) =
      ofFun (fun _ : Space n => (lam q : ℂ)) analyticAt_const *
        (V.tree.array sign).coeff (exponentOfCoordinates m lam) := by
  simp only [exponentWeightArray, exponentCoordinates_ofCoordinates]

private theorem fiber_germ_on (V : PacketAtlas Tag F n b) (q : Fin m)
    (W : PacketAtlas Tag F n b) (sign : Bool) (lam μ : Space m) :
    (ofFun (fun _ : Space n => (lam q : ℂ)) analyticAt_const *
        (V.tree.array sign).coeff (exponentOfCoordinates m lam)) *
      (W.tree.array sign).coeff (exponentOfCoordinates m μ) =
    (exponentWeightArray q (V.tree.array sign)).coeff (exponentOfCoordinates m lam) *
      (W.tree.array sign).coeff (exponentOfCoordinates m μ) :=
  congrArg (fun z => z * (W.tree.array sign).coeff (exponentOfCoordinates m μ))
    (weight_germ V q sign lam).symm

private theorem fiber_germ_zero {C : PacketCore Tag F n b} {p : Fin m} {π : Space p.val}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (hpre : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    (q : Fin m) (hq : p ≤ q) (sign : Bool) (lam μ : Space m)
    (hbad : ¬ UnderPrefix p π ⟨Fin.last m, lam⟩ ∨
      ¬ UnderPrefix q (0 : Space q.val) ⟨Fin.last m, μ⟩) :
    (exponentWeightArray q (V.tree.array sign)).coeff (exponentOfCoordinates m lam) *
      ((symAtlas V σ q).tree.array sign).coeff (exponentOfCoordinates m μ) = 0 := by
  rcases hbad with hL | hR
  · have h0 := tail_zero_off V π hpre sign lam hL
    simp only [exponentWeightArray, h0, mul_zero, zero_mul]
  · have h0 := symbol_zero_off V σ hq sign μ hR
    simp only [h0, mul_zero]

private def fiberOC {C : PacketCore Tag F n b} {p : Fin m} {π : Space p.val}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (hpre : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    (q : Fin m) (hq : p ≤ q) (sign : Bool) (ν : Space m)
    (idx : RawProductIndex (weightFamily V p π q)
      (prefixFamily (symAtlas V σ q) q 0) sign (Fin.last m) ν) :
    OrdinaryCoefficient n b
      ((exponentWeightArray q (V.tree.array sign)).coeff
          (exponentOfCoordinates m idx.val.1) *
        ((symAtlas V σ q).tree.array sign).coeff
          (exponentOfCoordinates m idx.val.2)) :=
  if hL : UnderPrefix p π ⟨Fin.last m, idx.val.1⟩ then
    if hR : UnderPrefix q (0 : Space q.val) ⟨Fin.last m, idx.val.2⟩ then
      ordinaryCoefficientRewrite
        (fiber_germ_on V q (symAtlas V σ q) sign idx.val.1 idx.val.2)
        (ordinaryCoefficientMul
          (ordinaryCoefficientMul (constOC (idx.val.1 q : ℂ))
            (V.coefficient sign idx.val.1))
          ((symAtlas V σ q).coefficient sign idx.val.2))
    else
      ordinaryCoefficientRewrite
        (fiber_germ_zero V slot σ hpre q hq sign idx.val.1 idx.val.2 (Or.inr hR)).symm
        zeroOC
  else
    ordinaryCoefficientRewrite
      (fiber_germ_zero V slot σ hpre q hq sign idx.val.1 idx.val.2 (Or.inl hL)).symm
      zeroOC

private def bandOC {C : PacketCore Tag F n b} {p : Fin m} {π : Space p.val}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (hpre : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    (q : Fin m) (hq : p ≤ q) (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b
      ((exponentWeightArray q (V.tree.array sign) *
          ((symAtlas V σ q).tree.array sign)).coeff (exponentOfCoordinates m ν)) :=
  ordinaryCoefficientRewrite
    (weightedLeafCoefficient V p q π (symAtlas V σ q) sign ν).symm
    (ordinaryCoefficientSum fun idx => fiberOC V slot σ hpre q hq sign ν idx)

private theorem term_eq_band {C : PacketCore Tag F n b} {p : Fin m}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (q : Fin m)
    (hq : p ≤ q) (sign : Bool) (ν : Space m) :
    ((exponentWeightArray q (V.tree.array sign) *
        ((symAtlas V σ q).tree.array sign)).coeff (exponentOfCoordinates m ν)) =
      (derivTermArray V slot σ sign q).coeff (exponentOfCoordinates m ν) := by
  simp [derivTermArray, dif_pos hq, symAtlas_pos V σ hq]

private theorem term_eq_zero {C : PacketCore Tag F n b} {p : Fin m}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (q : Fin m)
    (hnq : ¬ p ≤ q) (sign : Bool) (ν : Space m) :
    (derivTermArray V slot σ sign q).coeff (exponentOfCoordinates m ν) = 0 := by
  simp [derivTermArray, dif_neg hnq, CoefficientArray.coeff_zero, Pi.zero_apply]

private def derivTermOC {C : PacketCore Tag F n b} {p : Fin m} {π : Space p.val}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (hpre : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    (q : Fin m) (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b
      ((derivTermArray V slot σ sign q).coeff (exponentOfCoordinates m ν)) :=
  if hq : p ≤ q then
    ordinaryCoefficientRewrite (term_eq_band V slot σ q hq sign ν)
      (bandOC V slot σ hpre q hq sign ν)
  else
    ordinaryCoefficientRewrite (term_eq_zero V slot σ q hq sign ν).symm zeroOC

/-- An unreachable terminal prefix has zero slot coefficient.
Source: 03-separation.tex:73–76; 04-calculus.tex:387–402. -/
private theorem slotCoeff_unreachable (V : PacketAtlas Tag F n b)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) (ν : Space m)
    (hν : ¬ reachableRawPrefix V.tree sign (le_refl m) ν) :
    (slotDerivativeArray slot (V.tree.array sign)).coeff (exponentOfCoordinates m ν) = 0 := by
  classical
  have hpath : ¬ ∀ i : Fin m,
      ν i ∈ V.tree.children sign
        ⟨i.val, lt_of_lt_of_le i.isLt (le_refl m)⟩
        (fun l => ν ⟨l.val, lt_trans l.isLt i.isLt⟩) := hν
  push_neg at hpath
  obtain ⟨i, hi⟩ := hpath
  have hidx : (⟨i.val, lt_of_lt_of_le i.isLt (le_refl m)⟩ : Fin m) = i :=
    Fin.ext rfl
  have hchildren :
      V.tree.children sign
        ⟨i.val, lt_of_lt_of_le i.isLt (le_refl m)⟩
        (fun l => ν ⟨l.val, lt_trans l.isLt i.isLt⟩) =
      V.tree.children sign i (PacketLabel.takePrefix ν i) := by
    cases hidx
    rfl
  have hmiss : ν i ∉ V.tree.children sign i (PacketLabel.takePrefix ν i) := by
    intro hmem
    apply hi
    rw [hchildren]
    exact hmem
  have hzero := V.tree.absent_leaf sign ν i hmiss
  simp only [slotDerivativeArray, hzero, coefficientSlotDerivative_zero]

/-- The slot coefficient uses zero on an unreachable leaf, with the same guard as
`derivSlotTerm`. Source: 03-separation.tex:73–76; 04-calculus.tex:387–402. -/
private def guardedSlotOrdinary (V : PacketAtlas Tag F n b)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b
      ((slotDerivativeArray slot (V.tree.array sign)).coeff (exponentOfCoordinates m ν)) :=
  if hν : reachableRawPrefix V.tree sign (le_refl m) ν then
    slotOrdinary slot (V.coefficient sign ν)
  else ordinaryCoefficientRewrite (slotCoeff_unreachable V slot sign ν hν).symm zeroOC

private def derivOrdinary {C : PacketCore Tag F n b} {p : Fin m} {π : Space p.val}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (hpre : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    (sign : Bool) (ν : Space m) :
    OrdinaryCoefficient n b
      ((derivCoeffArray V slot σ sign).coeff (exponentOfCoordinates m ν)) :=
  ordinaryCoefficientRewrite
    (derivCoeff_point V slot σ sign (exponentOfCoordinates m ν)).symm
    (ordinaryCoefficientAdd (guardedSlotOrdinary V slot sign ν)
      (ordinaryCoefficientSum fun q : Fin m => derivTermOC V slot σ hpre q sign ν))

private theorem jet_absent_value (V : PacketAtlas Tag F n b)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) (j : Fin m) (α : Space j.val)
    (a : ℝ) (ha : a ∉ V.tree.children sign j α)
    (r : (liftedIndependentJet (V.raw sign (PacketLabel.child j α a)) [slot]).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ (liftedIndependentJet (V.raw sign (PacketLabel.child j α a)) [slot]).domain r) :
    (liftedIndependentJet (V.raw sign (PacketLabel.child j α a)) [slot]).value r x = 0 := by
  have hEq : EqOn ((V.raw sign (PacketLabel.child j α a)).value r)
      (fun _ : ComplexSpace (n + k) => 0)
      ((V.raw sign (PacketLabel.child j α a)).domain r) := by
    intro y hy
    exact V.absent_raw sign j α a ha r y hy
  exact (complexJet_eqOn ((V.raw sign (PacketLabel.child j α a)).domain_open r) hEq slot hx).trans
    (complexJet_const_zero slot x)

private theorem mixedFold_absent (V : PacketAtlas Tag F n b)
    (S : Fin m → PacketAtlas Tag F n b) (p : Fin m) (π : Space p.val) (sign : Bool)
    (j : Fin m) (α : Space j.val) (a : ℝ) (L : List (Fin m)) :
    (∀ q ∈ L, a ∉ rawProductChildren V.tree (S q).tree sign j α) →
    ∀ (R : (mixedFold V S p π sign L (PacketLabel.child j α a).1
        (Fin.snoc α a)).Representative) (x : ComplexSpace (n + k)),
      (mixedFold V S p π sign L (PacketLabel.child j α a).1 (Fin.snoc α a)).value R x = 0 := by
  induction L with
  | nil =>
    intro _ R x
    rfl
  | cons q L ih =>
    intro hL R x
    have hhead : a ∉ rawProductChildren V.tree (S q).tree sign j α :=
      hL q (by simp)
    have htail : ∀ t ∈ L, a ∉ rawProductChildren V.tree (S t).tree sign j α :=
      fun t ht => hL t (List.mem_cons_of_mem q ht)
    have hv : (mixedFold V S p π sign (q :: L) (PacketLabel.child j α a).1
        (Fin.snoc α a)).value R x =
      (liftedRawProduct (weightFamily V p π q) (prefixFamily (S q) q 0) sign
          (PacketLabel.child j α a).1 (Fin.snoc α a)).value R.repF x +
        (mixedFold V S p π sign L (PacketLabel.child j α a).1
          (Fin.snoc α a)).value R.repG x := by
      simp only [mixedFold, List.foldr, liftedAdd]
    have hprod := liftedRawProduct_absent (weightFamily V p π q)
      (prefixFamily (S q) q 0) sign j α a hhead R.repF x
    have hrest := ih htail R.repG x
    exact hv.trans ((congrArg₂ HAdd.hAdd hprod hrest).trans (zero_add (0 : ℂ)))

/-- The slot term of a derivative raw at a child label of an absent branch vanishes on its
domain: on reachable prefixes it is the independent jet of the raw, which is zero there, and
elsewhere it is the zero constant. Source: 03-separation.tex:73–76; 04-calculus.tex:387–402. -/
private theorem derivSlotTerm_absent (V : PacketAtlas Tag F n b)
    (slot : ComplexDerivativeSlot (n + k)) (sign : Bool) (j : Fin m) (α : Space j.val)
    (a : ℝ) (ha : a ∉ V.tree.children sign j α)
    (r : (derivSlotTerm V slot sign (PacketLabel.child j α a)).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ (derivSlotTerm V slot sign (PacketLabel.child j α a)).domain r) :
    (derivSlotTerm V slot sign (PacketLabel.child j α a)).value r x = 0 := by
  by_cases hreach : Hilbert16.PacketCalculus.reachableRawPrefix V.tree sign
      (Nat.lt_succ_iff.mp (PacketLabel.child j α a).1.isLt) (PacketLabel.child j α a).2
  · have hEq : derivSlotTerm V slot sign (PacketLabel.child j α a) =
        liftedIndependentJet (V.raw sign (PacketLabel.child j α a)) [slot] := by
      unfold derivSlotTerm
      rw [if_pos hreach]
    rw [lifted_value_eq hEq r x]
    exact jet_absent_value V slot sign j α a ha (hEq ▸ r) x (lifted_mem_eq hEq hx)
  · have hEq : derivSlotTerm V slot sign (PacketLabel.child j α a) =
        liftedConstant Tag (n + k) 0 := by
      unfold derivSlotTerm
      rw [if_neg hreach]
    rw [lifted_value_eq hEq r x]
    rfl

private theorem deriv_absent {C : PacketCore Tag F n b} {p : Fin m} {π : Space p.val}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot) (sign : Bool)
    (j : Fin m) (α : Space j.val) (a : ℝ)
    (ha : a ∉ derivChildren V (symAtlas V σ) p sign j α)
    (r : (derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.child j α a)).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ (derivRaw V (symAtlas V σ) p π slot sign
      (PacketLabel.child j α a)).domain r) :
    (derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.child j α a)).value r x = 0 := by
  have hnotV : a ∉ V.tree.children sign j α := fun hin => ha (Or.inl hin)
  by_cases hle : (PacketLabel.child j α a).1.val ≤ p.val
  · have hraw : derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.child j α a) =
        derivSlotTerm V slot sign (PacketLabel.child j α a) := by
      rw [derivRaw, if_pos hle]
    rw [lifted_value_eq hraw r x]
    exact derivSlotTerm_absent V slot sign j α a hnotV (hraw ▸ r) x (lifted_mem_eq hraw hx)
  · have hraw : derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.child j α a) =
        liftedAdd (derivSlotTerm V slot sign (PacketLabel.child j α a))
          (mixedFold V (symAtlas V σ) p π sign
            ((bandsFrom p).toList.filter fun q =>
              q.val < (PacketLabel.child j α a).1.val)
            (PacketLabel.child j α a).1 (Fin.snoc α a)) := by
      rw [derivRaw, if_neg hle, mixedRaw_eq]
      rfl
    have hmem := lifted_mem_eq hraw hx
    rw [lifted_value_eq hraw r x]
    have hjet := derivSlotTerm_absent V slot sign j α a hnotV (hraw ▸ r).repF x hmem.1
    have hmix := mixedFold_absent V (symAtlas V σ) p π sign j α a
      ((bandsFrom p).toList.filter fun q => q.val < (PacketLabel.child j α a).1.val)
      (by
        intro q hq
        have hqb : q ∈ bandsFrom p := Finset.mem_toList.mp (List.mem_filter.mp hq).1
        intro hin
        exact ha (Or.inr (Set.mem_iUnion₂.mpr ⟨q, hqb, by simpa [rawProductTree] using hin⟩)))
      (hraw ▸ r).repG x
    change (derivSlotTerm V slot sign (PacketLabel.child j α a)).value (hraw ▸ r).repF x +
      (mixedFold V (symAtlas V σ) p π sign
        ((bandsFrom p).toList.filter fun q => q.val < (PacketLabel.child j α a).1.val)
        (PacketLabel.child j α a).1 (Fin.snoc α a)).value (hraw ▸ r).repG x = 0
    rw [hjet, hmix, zero_add]

private theorem prefix_on_value (W : PacketAtlas Tag F n b) (q : Fin m) (sign : Bool)
    (μ : Space m) (hU : UnderPrefix q (0 : Space q.val) ⟨Fin.last m, μ⟩)
    (R : ((prefixFamily W q 0).raw sign ⟨Fin.last m, μ⟩).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ ((prefixFamily W q 0).raw sign ⟨Fin.last m, μ⟩).domain R)
    (hord : ordProj n k x ∈ (W.coefficient sign μ).domain) :
    ((prefixFamily W q 0).raw sign ⟨Fin.last m, μ⟩).value R x =
      (W.coefficient sign μ).value (ordProj n k x) := by
  have hleaf : (⟨Fin.last m, μ⟩ : PacketLabel m) = PacketLabel.leaf m μ := rfl
  have heq : (prefixFamily W q 0).raw sign ⟨Fin.last m, μ⟩ =
      W.raw sign (PacketLabel.leaf m μ) := by
    simp only [prefixFamily]
    rw [if_pos hU, hleaf]
  revert R hx
  rw [heq]
  intro R hx
  have hterm := W.terminal_identity sign μ R x hx
    (by rw [← ordProj_apply]; exact hord)
  rw [hterm, ← ordProj_apply]

private theorem prefix_off_value (W : PacketAtlas Tag F n b) (q : Fin m) (sign : Bool)
    (μ : Space m) (hU : ¬ UnderPrefix q (0 : Space q.val) ⟨Fin.last m, μ⟩)
    (R : ((prefixFamily W q 0).raw sign ⟨Fin.last m, μ⟩).Representative)
    (x : ComplexSpace (n + k)) :
    ((prefixFamily W q 0).raw sign ⟨Fin.last m, μ⟩).value R x = 0 := by
  have heq : (prefixFamily W q 0).raw sign ⟨Fin.last m, μ⟩ =
      liftedConstant Tag (n + k) 0 := by
    simp only [prefixFamily]
    rw [if_neg hU]
  rw [lifted_value_eq heq R x]
  rfl

private theorem weight_on_value (V : PacketAtlas Tag F n b) (p q : Fin m) (π : Space p.val)
    (sign : Bool) (lam : Space m) (hU : UnderPrefix p π ⟨Fin.last m, lam⟩)
    (R : ((weightFamily V p π q).raw sign ⟨Fin.last m, lam⟩).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ ((weightFamily V p π q).raw sign ⟨Fin.last m, lam⟩).domain R)
    (hord : ordProj n k x ∈ (V.coefficient sign lam).domain) :
    ((weightFamily V p π q).raw sign ⟨Fin.last m, lam⟩).value R x =
      (lam q : ℂ) * (V.coefficient sign lam).value (ordProj n k x) := by
  have hleaf : (⟨Fin.last m, lam⟩ : PacketLabel m) = PacketLabel.leaf m lam := rfl
  have hconst : ∀ (h : q.val < m), (lam ⟨q.val, h⟩ : ℂ) = (lam q : ℂ) :=
    fun _ => congrArg (fun i : Fin m => (lam i : ℂ)) (Fin.ext rfl)
  have heq : (weightFamily V p π q).raw sign ⟨Fin.last m, lam⟩ =
      liftedMul (liftedConstant Tag (n + k) (lam q : ℂ))
        (V.raw sign (PacketLabel.leaf m lam)) := by
    simp only [weightFamily]
    rw [dif_pos ⟨q.isLt, hU⟩]
    exact congrArg₂ (fun z g => liftedMul (liftedConstant Tag (n + k) z) g)
      (hconst _) (congrArg (V.raw sign) hleaf)
  revert R hx
  rw [heq]
  intro R hx
  have hval : (liftedMul (liftedConstant Tag (n + k) (lam q : ℂ))
      (V.raw sign (PacketLabel.leaf m lam))).value R x =
      (lam q : ℂ) * (V.raw sign (PacketLabel.leaf m lam)).value R.repG x := by
    simp [liftedMul, liftedConstant]
  rw [hval]
  have hmem : x ∈ (V.raw sign (PacketLabel.leaf m lam)).domain R.repG := by
    simp only [liftedMul] at hx
    exact hx.2
  have hterm := V.terminal_identity sign lam R.repG x hmem
    (by rw [← ordProj_apply]; exact hord)
  rw [hterm, ← ordProj_apply]

private theorem weight_off_value (V : PacketAtlas Tag F n b) (p q : Fin m) (π : Space p.val)
    (sign : Bool) (lam : Space m) (hU : ¬ UnderPrefix p π ⟨Fin.last m, lam⟩)
    (R : ((weightFamily V p π q).raw sign ⟨Fin.last m, lam⟩).Representative)
    (x : ComplexSpace (n + k)) :
    ((weightFamily V p π q).raw sign ⟨Fin.last m, lam⟩).value R x = 0 := by
  have heq : (weightFamily V p π q).raw sign ⟨Fin.last m, lam⟩ =
      liftedConstant Tag (n + k) 0 := by
    simp only [weightFamily]
    rw [dif_neg (fun h => hU h.2)]
  rw [lifted_value_eq heq R x]
  rfl

private theorem fiber_value {C : PacketCore Tag F n b} {p : Fin m} {π : Space p.val}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (hpre : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    (q : Fin m) (hq : p ≤ q) (sign : Bool) (ν : Space m)
    (idx : RawProductIndex (weightFamily V p π q)
      (prefixFamily (symAtlas V σ q) q 0) sign (Fin.last m) ν)
    (left : ((weightFamily V p π q).raw sign ⟨Fin.last m, idx.val.1⟩).Representative)
    (right : ((prefixFamily (symAtlas V σ q) q 0).raw sign ⟨Fin.last m, idx.val.2⟩).Representative)
    (x : ComplexSpace (n + k))
    (hxL : x ∈ ((weightFamily V p π q).raw sign ⟨Fin.last m, idx.val.1⟩).domain left)
    (hxR : x ∈ ((prefixFamily (symAtlas V σ q) q 0).raw sign
      ⟨Fin.last m, idx.val.2⟩).domain right)
    (hdom : ordProj n k x ∈ (fiberOC V slot σ hpre q hq sign ν idx).domain) :
    ((weightFamily V p π q).raw sign ⟨Fin.last m, idx.val.1⟩).value left x *
      ((prefixFamily (symAtlas V σ q) q 0).raw sign ⟨Fin.last m, idx.val.2⟩).value right x =
      (fiberOC V slot σ hpre q hq sign ν idx).value (ordProj n k x) := by
  by_cases hL : UnderPrefix p π ⟨Fin.last m, idx.val.1⟩
  · by_cases hR : UnderPrefix q (0 : Space q.val) ⟨Fin.last m, idx.val.2⟩
    · have hfac : ordProj n k x ∈ (V.coefficient sign idx.val.1).domain ∩
          ((symAtlas V σ q).coefficient sign idx.val.2).domain := by
        simpa [fiberOC, hL, hR, constOC, ordinaryCoefficientMul,
          ordinaryCoefficientRewrite] using hdom
      rw [weight_on_value V p q π sign idx.val.1 hL left x hxL hfac.1,
        prefix_on_value (symAtlas V σ q) q sign idx.val.2 hR right x hxR hfac.2]
      simp [fiberOC, hL, hR, constOC, ordinaryCoefficientMul, ordinaryCoefficientRewrite]
    · rw [prefix_off_value (symAtlas V σ q) q sign idx.val.2 hR right x, mul_zero]
      simp [fiberOC, hL, hR, zeroOC, ordinaryCoefficientRewrite]
  · rw [weight_off_value V p q π sign idx.val.1 hL left x, zero_mul]
    simp [fiberOC, hL, zeroOC, ordinaryCoefficientRewrite]

private theorem band_value {C : PacketCore Tag F n b} {p : Fin m} {π : Space p.val}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (hpre : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    (q : Fin m) (hq : p ≤ q) (sign : Bool) (ν : Space m)
    (R : (liftedRawProduct (weightFamily V p π q)
      (prefixFamily (symAtlas V σ q) q 0) sign (Fin.last m) ν).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ (liftedRawProduct (weightFamily V p π q)
      (prefixFamily (symAtlas V σ q) q 0) sign (Fin.last m) ν).domain R)
    (hdom : ordProj n k x ∈ (bandOC V slot σ hpre q hq sign ν).domain) :
    (liftedRawProduct (weightFamily V p π q)
      (prefixFamily (symAtlas V σ q) q 0) sign (Fin.last m) ν).value R x =
      (bandOC V slot σ hpre q hq sign ν).value (ordProj n k x) := by
  have hmem := (R.mem_domain x).mp hx
  simp only [bandOC, ordinaryCoefficientRewrite, ordinaryCoefficientSum]
  refine Finset.sum_congr rfl ?_
  intro idx _
  exact fiber_value V slot σ hpre q hq sign ν idx (R.left idx) (R.right idx) x
    (hmem idx).1 (hmem idx).2 (mem_iInter.mp hdom idx)

private theorem mixed_list_value {C : PacketCore Tag F n b} {p : Fin m} {π : Space p.val}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (hpre : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    (sign : Bool) (ν : Space m) (L : List (Fin m)) :
    (∀ q ∈ L, p ≤ q) →
    ∀ (x : ComplexSpace (n + k))
      (hdom : ∀ q (hq : p ≤ q),
        ordProj n k x ∈ (bandOC V slot σ hpre q hq sign ν).domain)
      (R : (mixedFold V (symAtlas V σ) p π sign L (Fin.last m) ν).Representative)
      (hx : x ∈ (mixedFold V (symAtlas V σ) p π sign L (Fin.last m) ν).domain R),
      (mixedFold V (symAtlas V σ) p π sign L (Fin.last m) ν).value R x =
        (L.map (fun q => (derivTermOC V slot σ hpre q sign ν).value (ordProj n k x))).sum := by
  induction L with
  | nil =>
    intro _ x _ R _
    rfl
  | cons q L ih =>
    intro hL x hdom R hx
    have hq : p ≤ q := hL q (by simp)
    have hv : (mixedFold V (symAtlas V σ) p π sign (q :: L) (Fin.last m) ν).value R x =
        (liftedRawProduct (weightFamily V p π q)
          (prefixFamily (symAtlas V σ q) q 0) sign (Fin.last m) ν).value R.repF x +
        (mixedFold V (symAtlas V σ) p π sign L (Fin.last m) ν).value R.repG x := by
      simp only [mixedFold, List.foldr, liftedAdd]
    have hprod := band_value V slot σ hpre q hq sign ν R.repF x hx.1 (hdom q hq)
    have hterm : (bandOC V slot σ hpre q hq sign ν).value (ordProj n k x) =
        (derivTermOC V slot σ hpre q sign ν).value (ordProj n k x) := by
      simp [derivTermOC, hq, ordinaryCoefficientRewrite]
    have hrest := ih (fun t ht => hL t (List.mem_cons_of_mem q ht)) x hdom R.repG hx.2
    simpa [List.map_cons, List.sum_cons] using
      hv.trans (congrArg₂ HAdd.hAdd (hprod.trans hterm) hrest)

private theorem deriv_terminal {C : PacketCore Tag F n b} {p : Fin m} {π : Space p.val}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (hpre : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩)
    (sign : Bool) (ν : Space m)
    (r : (derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.leaf m ν)).Representative)
    (x : ComplexSpace (n + k))
    (hx : x ∈ (derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.leaf m ν)).domain r)
    (hdom : (fun j => x (Fin.castAdd k j)) ∈ (derivOrdinary V slot σ hpre sign ν).domain) :
    (derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.leaf m ν)).value r x =
      (derivOrdinary V slot σ hpre sign ν).value (fun j => x (Fin.castAdd k j)) := by
  have hnot : ¬ (PacketLabel.leaf m ν).1.val ≤ p.val := by
    intro hle
    have hm : m ≤ p.val := by simpa [PacketLabel.leaf] using hle
    exact Nat.lt_irrefl m (Nat.lt_of_le_of_lt hm p.isLt)
  have hpoint : ordProj n k x = fun j => x (Fin.castAdd k j) := ordProj_apply n k x
  have hdomO : ordProj n k x ∈ (derivOrdinary V slot σ hpre sign ν).domain := by
    rw [hpoint]
    exact hdom
  by_cases hreach : reachableRawPrefix V.tree sign (le_refl m) ν
  · have hreachLeaf : reachableRawPrefix V.tree sign
        (Nat.lt_succ_iff.mp (PacketLabel.leaf m ν).1.isLt) (PacketLabel.leaf m ν).2 := by
      simpa [PacketLabel.leaf] using hreach
    have hraw : derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.leaf m ν) =
        liftedAdd (liftedIndependentJet (V.raw sign (PacketLabel.leaf m ν)) [slot])
          (mixedFold V (symAtlas V σ) p π sign (bandsFrom p).toList (Fin.last m) ν) := by
      rw [derivRaw, if_neg hnot, derivSlotTerm, if_pos hreachLeaf, mixedRaw_eq,
        bands_filter_leaf p ν]
      rfl
    have hord : ordProj n k x ∈ (V.coefficient sign ν).domain := by
      have h := hdomO
      simp only [derivOrdinary, ordinaryCoefficientRewrite, ordinaryCoefficientAdd,
        ordinaryCoefficientSum] at h
      simpa [guardedSlotOrdinary, slotOrdinary, hreach] using h.1
    have hmem := lifted_mem_eq hraw hx
    rw [lifted_value_eq hraw r x]
    have hjet : (liftedIndependentJet (V.raw sign (PacketLabel.leaf m ν)) [slot]).value
          (hraw ▸ r).repF x =
        slotCoeffValue slot (V.coefficient sign ν).value (ordProj n k x) := by
      let ρ := (hraw ▸ r).repF
      have hEq : EqOn ((V.raw sign (PacketLabel.leaf m ν)).value ρ)
          ((V.coefficient sign ν).value ∘ ordProj n k)
          ((V.raw sign (PacketLabel.leaf m ν)).domain ρ ∩
            ordProj n k ⁻¹' (V.coefficient sign ν).domain) := by
        intro y hy
        have hyproj : (fun j => y (Fin.castAdd k j)) ∈ (V.coefficient sign ν).domain := by
          rw [← ordProj_apply]
          exact hy.2
        have hti := V.terminal_identity sign ν ρ y hy.1 hyproj
        rw [hti]
        exact congrArg (V.coefficient sign ν).value (ordProj_apply n k y)
      have hopen : IsOpen ((V.raw sign (PacketLabel.leaf m ν)).domain ρ ∩
          ordProj n k ⁻¹' (V.coefficient sign ν).domain) :=
        ((V.raw sign (PacketLabel.leaf m ν)).domain_open ρ).inter
          ((V.coefficient sign ν).domain_open.preimage (ordProj n k).continuous)
      have hjeq := complexJet_eqOn hopen hEq slot ⟨hmem.1, hord⟩
      exact hjeq.trans (slotJet_proj slot (V.coefficient sign ν).domain_open
        (V.coefficient sign ν).analytic hord)
    have hbands : ∀ q ∈ (bandsFrom p).toList, p ≤ q := by
      intro q hq
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
    have hdomB : ∀ q (hq : p ≤ q),
        ordProj n k x ∈ (bandOC V slot σ hpre q hq sign ν).domain := by
      intro q hq
      have h := hdomO
      simp only [derivOrdinary, ordinaryCoefficientRewrite, ordinaryCoefficientAdd,
        ordinaryCoefficientSum] at h
      have ht : ordProj n k x ∈ (derivTermOC V slot σ hpre q sign ν).domain :=
        mem_iInter.mp h.2 q
      simpa [derivTermOC, hq, ordinaryCoefficientRewrite] using ht
    have hmix := mixed_list_value V slot σ hpre sign ν (bandsFrom p).toList hbands x hdomB
      (hraw ▸ r).repG hmem.2
    have hsum : ((bandsFrom p).toList.map (fun q =>
        (derivTermOC V slot σ hpre q sign ν).value (ordProj n k x))).sum =
        ∑ q : Fin m, (derivTermOC V slot σ hpre q sign ν).value (ordProj n k x) := by
      let f := fun q => (derivTermOC V slot σ hpre q sign ν).value (ordProj n k x)
      have hlist : ((bandsFrom p).toList.map f).sum = ∑ q ∈ bandsFrom p, f q := by
        rw [← List.sum_toFinset f (Finset.nodup_toList _), Finset.toList_toFinset]
      rw [hlist, bandsFrom, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro q _
      by_cases hq : p ≤ q
      · simp [f, hq]
      · have h0 : f q = 0 := by
          simp [f, derivTermOC, hq, zeroOC, ordinaryCoefficientRewrite]
        simp [f, hq, h0]
    have hordv : (derivOrdinary V slot σ hpre sign ν).value (ordProj n k x) =
        slotCoeffValue slot (V.coefficient sign ν).value (ordProj n k x) +
          ∑ q : Fin m, (derivTermOC V slot σ hpre q sign ν).value (ordProj n k x) := by
      simp [derivOrdinary, ordinaryCoefficientRewrite, ordinaryCoefficientAdd,
        ordinaryCoefficientSum, guardedSlotOrdinary, hreach, slotOrdinary]
    change (liftedIndependentJet (V.raw sign (PacketLabel.leaf m ν)) [slot]).value
        (hraw ▸ r).repF x +
      (mixedFold V (symAtlas V σ) p π sign (bandsFrom p).toList (Fin.last m) ν).value
        (hraw ▸ r).repG x =
      (derivOrdinary V slot σ hpre sign ν).value (fun j => x (Fin.castAdd k j))
    rw [hjet, hmix, hsum]
    rw [← hordv, hpoint]
  · have hslotzero :
        (slotDerivativeArray slot (V.tree.array sign)).coeff
          (exponentOfCoordinates m ν) = 0 :=
      slotCoeff_unreachable V slot sign ν hreach
    have hnotReachLeaf : ¬ reachableRawPrefix V.tree sign
        (Nat.lt_succ_iff.mp (PacketLabel.leaf m ν).1.isLt) (PacketLabel.leaf m ν).2 := by
      intro h
      apply hreach
      simpa [PacketLabel.leaf] using h
    have hguard : guardedSlotOrdinary V slot sign ν =
        ordinaryCoefficientRewrite hslotzero.symm zeroOC := by
      simp [guardedSlotOrdinary, hreach, hslotzero]
    have hraw : derivRaw V (symAtlas V σ) p π slot sign (PacketLabel.leaf m ν) =
        liftedAdd (liftedConstant Tag (n + k) 0)
          (mixedFold V (symAtlas V σ) p π sign (bandsFrom p).toList (Fin.last m) ν) := by
      rw [derivRaw, if_neg hnot, derivSlotTerm, if_neg hnotReachLeaf, mixedRaw_eq,
        bands_filter_leaf p ν]
      rfl
    have hmem := lifted_mem_eq hraw hx
    rw [lifted_value_eq hraw r x]
    have hbands : ∀ q ∈ (bandsFrom p).toList, p ≤ q := by
      intro q hq
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hq)).2
    have hdomB : ∀ q (hq : p ≤ q),
        ordProj n k x ∈ (bandOC V slot σ hpre q hq sign ν).domain := by
      intro q hq
      have h := hdomO
      simp only [derivOrdinary, ordinaryCoefficientRewrite, ordinaryCoefficientAdd,
        ordinaryCoefficientSum] at h
      have ht : ordProj n k x ∈ (derivTermOC V slot σ hpre q sign ν).domain :=
        mem_iInter.mp h.2 q
      simpa [derivTermOC, hq, ordinaryCoefficientRewrite] using ht
    have hmix := mixed_list_value V slot σ hpre sign ν (bandsFrom p).toList hbands x hdomB
      (hraw ▸ r).repG hmem.2
    have hsum : ((bandsFrom p).toList.map (fun q =>
        (derivTermOC V slot σ hpre q sign ν).value (ordProj n k x))).sum =
        ∑ q : Fin m, (derivTermOC V slot σ hpre q sign ν).value (ordProj n k x) := by
      let f := fun q => (derivTermOC V slot σ hpre q sign ν).value (ordProj n k x)
      have hlist : ((bandsFrom p).toList.map f).sum = ∑ q ∈ bandsFrom p, f q := by
        rw [← List.sum_toFinset f (Finset.nodup_toList _), Finset.toList_toFinset]
      rw [hlist, bandsFrom, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro q _
      by_cases hq : p ≤ q
      · simp [f, hq]
      · have h0 : f q = 0 := by
          simp [f, derivTermOC, hq, zeroOC, ordinaryCoefficientRewrite]
        simp [f, hq, h0]
    have hordv : (derivOrdinary V slot σ hpre sign ν).value (ordProj n k x) =
        (0 : ℂ) +
          ∑ q : Fin m, (derivTermOC V slot σ hpre q sign ν).value (ordProj n k x) := by
      simp [derivOrdinary, ordinaryCoefficientRewrite, ordinaryCoefficientAdd,
        ordinaryCoefficientSum, hguard, zeroOC]
    change (liftedConstant Tag (n + k) 0).value (hraw ▸ r).repF x +
      (mixedFold V (symAtlas V σ) p π sign (bandsFrom p).toList (Fin.last m) ν).value
        (hraw ▸ r).repG x =
      (derivOrdinary V slot σ hpre sign ν).value (fun j => x (Fin.castAdd k j))
    rw [hmix, hsum]
    simp only [liftedConstant]
    rw [← hordv, hpoint]

/- Proof sketch. Tree: children `derivChildren` (left-finite: a finite union of left-finite
sets, `unionTreeChildren_finite`, `rawProductChildren_left_finite`); array
`slotDerivativeArray slot A + Σ_{q ≥ p} exponentWeightArray q A * (σ q).atlas array` (as
coefficient arrays; `toHahnSeries` is additive and multiplicative, `rawProductTree_array`);
`absent_leaf` from those of the summands and products (a leaf outside the union children is
outside every summand tree). Raws `derivRaw`; central `liftedIndependentJet V.central [slot]`
(holomorphic: a slot derivative of a holomorphic function); `root_coverage`/`root_identity`
from those of `V` (at the root label the derivative raw is `liftedIndependentJet` when `p = 0`;
for `p > 0` the root label is not under the prefix but the raw is still the slot derivative
of `V`'s root raw, plus the mixed part, which is empty at level `0`). Coefficients: the slot
derivative of the ordinary coefficient (`coefficientSlotDerivative`; zero for a free slot
since a terminal value depends only on the ordinary projection) plus the finite fiber sums of
products of ordinary coefficients (`rawProduct_leaf_coefficient`), weighted by `ν_q`;
`terminal_identity` accordingly. `absent_raw`: an absent child is absent from the tail tree
and from every product tree, so the slot derivative of a zero raw and every fiber product
vanish. Prefix support: by `prefix_support` of the tail (`hpre`) and the symbol support
(coordinates before `q ≥ p` vanish), every nonzero coefficient of the array keeps `π`. -/
/-- The derivative atlas: children of the tail and of its raw products with the symbols,
the formal monomial rule as array, the derivative raws.
Source: 04-calculus.tex:245–268,356–402. -/
theorem derivAtlas_exists {C : PacketCore Tag F n b} {p : Fin m} {π : Space p.val}
    (V : PacketAtlas Tag F n b) (slot : ComplexDerivativeSlot (n + k))
    (σ : ∀ q : Fin m, p ≤ q → OwningDerivativeSymbol C q slot)
    (hpre : ∀ sign ν, (V.tree.array sign).coeff ν ≠ 0 →
      ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩) :
    ∃ V' : PacketAtlas Tag F n b,
      V'.tree.children = derivChildren V (symAtlas V σ) p ∧
      (∀ sign, (V'.tree.array sign).toHahnSeries =
        (slotDerivativeArray slot (V.tree.array sign)).toHahnSeries +
          ∑ q : Fin m, if h : p ≤ q then
            (exponentWeightArray q (V.tree.array sign)).toHahnSeries *
              ((σ q h).atlas.tree.array sign).toHahnSeries
          else 0) ∧
      (∀ sign ν, (V'.tree.array sign).coeff ν ≠ 0 →
        ∀ (j : Fin m) (hj : j.val < p.val), exponentCoordinates m ν j = π ⟨j.val, hj⟩) ∧
      ∀ sign α, V'.raw sign α = derivRaw V (symAtlas V σ) p π slot sign α := by
  classical
  refine ⟨{
    tree := {
      children := derivChildren V (symAtlas V σ) p
      children_left_finite := fun sign j α M =>
        derivChildren_left_finite V σ sign j α M
      array := fun sign => derivCoeffArray V slot σ sign
      absent_leaf := fun sign ν j h =>
        deriv_absent_leaf V σ sign ν j h }
    raw := fun sign α => derivRaw V (symAtlas V σ) p π slot sign α
    raw_independent := fun sign α => derivRaw_independent V slot σ sign α
    central := liftedIndependentJet V.central [slot]
    central_holomorphic := deriv_central_holomorphic V slot
    root_coverage := fun sign r x hx => deriv_root_coverage V slot σ sign r x hx
    root_identity := fun sign lift x r s => deriv_root_identity V slot σ sign lift x r s
    coefficient := fun sign ν => derivOrdinary V slot σ hpre sign ν
    terminal_identity := fun sign ν r x hx hdom =>
      deriv_terminal V slot σ hpre sign ν r x hx hdom
    absent_raw := fun sign j α a ha r x hx =>
      deriv_absent V slot σ sign j α a ha r x hx
  }, rfl, fun sign => deriv_series V slot σ sign,
    fun sign g hg j hj => deriv_prefix V slot σ hpre sign g hg j hj,
    fun sign α => rfl⟩

end Hilbert16.OwningSymbols
