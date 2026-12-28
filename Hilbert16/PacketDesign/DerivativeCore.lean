import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Tactic.Abel
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandAnalytic
import Hilbert16.PacketCalculus.LiftedDerivatives
import Hilbert16.PacketDesign.Bridge
import Hilbert16.PacketDesign.CentralArithmetic
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.Retest.SupportAlgebra
/-!
# Packet core of a real-directional derivative

The central function and every raw label keep their representatives and
domains. Their values are the real-directional derivatives of the original
functions. Each terminal germ is that derivative of the old terminal germ.
A derivative in a free direction is zero, because a terminal value depends
only on the ordinary projection. Backgrounds, logarithms, the primitive
lift, cutoffs, and the real scale stay with the original core. The real
value is the real jet of the original real value.
Source: `04-calculus.tex:351–403`.
-/

noncomputable section

namespace Hilbert16.PacketDesign

open Hilbert16.Blueprint Hilbert16.Blueprint.ComplexOrdinaryGerm
open Hilbert16.PacketCalculus Set Filter ContinuousLinearMap
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The real-linear embedding of a real point into its complex coordinate. -/
def realEmbedding (d : ℕ) : Space d →L[ℝ] ComplexSpace d :=
  pi fun j => (Complex.ofRealCLM : ℝ →L[ℝ] ℂ).comp (proj j)

theorem realEmbedding_apply (d : ℕ) (t : Space d) :
    realEmbedding d t = fun j => (t j : ℂ) := by
  ext j
  rfl

theorem realEmbedding_single {d : ℕ} (i : Fin d) :
    realEmbedding d (Pi.single i (1 : ℝ)) = Pi.single i (1 : ℂ) := by
  ext t
  by_cases ht : t = i
  · subst ht
    simp [realEmbedding, Complex.ofRealCLM_apply]
  · simp [realEmbedding, ht, Complex.ofRealCLM_apply]

/-- Ordinary coordinates inside an ordinary-plus-free point. -/
def ordinaryProjection (n k : ℕ) : ComplexSpace (n + k) →L[ℝ] ComplexSpace n :=
  pi fun j => proj (Fin.castAdd k j)

theorem ordinaryProjection_castAdd (i : Fin n) :
    ordinaryProjection n k (Pi.single (Fin.castAdd k i) (1 : ℂ)) = Pi.single i (1 : ℂ) := by
  ext j
  by_cases hj : j = i
  · subst hj
    simp [ordinaryProjection]
  · simp [ordinaryProjection, hj]

theorem ordinaryProjection_free {j : Fin (n + k)} (h : ¬ j.val < n) :
    ordinaryProjection n k (Pi.single j (1 : ℂ)) = 0 := by
  have hle : n ≤ j.val := Nat.le_of_not_lt h
  let t : Fin k := ⟨j.val - n, by omega⟩
  have hj : j = Fin.natAdd n t := by
    apply Fin.ext
    simp [Fin.natAdd, t]
    omega
  rw [hj]
  ext i
  have hne : Fin.castAdd k i ≠ Fin.natAdd n t := by
    intro heq
    have := congrArg Fin.val heq
    simp [Fin.castAdd, Fin.natAdd] at this
    omega
  simp [ordinaryProjection, Pi.single_eq_of_ne hne]

theorem ordinaryProjection_apply (x : ComplexSpace (n + k)) :
    ordinaryProjection n k x = fun j => x (Fin.castAdd k j) := by
  ext j
  simp [ordinaryProjection]

/-- A real-directional derivative of an ordinary function. A free index contributes zero. -/
def coefficientJet {n k : ℕ} : List (Fin (n + k)) → (ComplexSpace n → ℂ) → ComplexSpace n → ℂ
  | [], f => f
  | j :: rest, f =>
      if h : j.val < n then
        fun x => fderiv ℝ (coefficientJet rest f) x (Pi.single ⟨j.val, h⟩ (1 : ℂ))
      else
        fun _ => 0

/-- The same derivative on ordinary germs. -/
def coefficientGermJet {n k : ℕ} {b : Space n} :
    List (Fin (n + k)) → ComplexOrdinaryGerm b → ComplexOrdinaryGerm b
  | [], c => c
  | j :: rest, c =>
      if h : j.val < n then
        directionalDerivative (Pi.single ⟨j.val, h⟩ (1 : ℝ)) (coefficientGermJet rest c)
      else
        0

theorem coefficientGermJet_zero {n k : ℕ} {b : Space n} (word : List (Fin (n + k))) :
    coefficientGermJet word (0 : ComplexOrdinaryGerm b) = 0 := by
  induction word with
  | nil => rfl
  | cons j rest ih =>
      unfold coefficientGermJet
      split
      · rw [ih, directionalDerivative_zero]
      · rfl

/-- Children stay. Each terminal germ is replaced by its real-directional derivative.
A zero germ stays zero, so the prefix support can only shrink. -/
def derivativePacketTree (word : List (Fin (n + k))) (T : PacketTree m n b) :
    PacketTree m n b where
  children := T.children
  children_left_finite := T.children_left_finite
  array := fun sign => {
    coeff := fun ν => coefficientGermJet word ((T.array sign).coeff ν)
    prefixLeftFinite := (T.array sign).prefixLeftFinite.mono (by
      intro ν
      simp only [Function.mem_support]
      intro hν hzero
      exact hν (by rw [hzero]; exact coefficientGermJet_zero word)) }
  absent_leaf := fun sign ν j hmem => by
    change coefficientGermJet word ((T.array sign).coeff (exponentOfCoordinates m ν)) = 0
    rw [T.absent_leaf sign ν j hmem, coefficientGermJet_zero]

theorem complexIndependentJet_zero {d : ℕ} (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word (0 : ComplexSpace d → ℂ) = 0 := by
  induction word with
  | nil => rfl
  | cons slot rest ih =>
      funext x
      rw [complexIndependentJet, ih]
      simp

theorem complexIndependentJet_eventuallyEq {d : ℕ} {f g : ComplexSpace d → ℂ}
    {x : ComplexSpace d} (h : f =ᶠ[𝓝 x] g) (word : List (ComplexDerivativeSlot d)) :
    complexIndependentJet word f =ᶠ[𝓝 x] complexIndependentJet word g := by
  induction word with
  | nil => exact h
  | cons slot rest ih =>
      filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
      simp only [complexIndependentJet, hy]

theorem complexIndependentJet_eqOn {d : ℕ} {f g : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hU : IsOpen U) (hfg : EqOn f g U)
    (word : List (ComplexDerivativeSlot d)) {x : ComplexSpace d} (hx : x ∈ U) :
    complexIndependentJet word f x = complexIndependentJet word g x :=
  (complexIndependentJet_eventuallyEq (by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hfg hy) word).self_of_nhds

/-- A real directional derivative of a holomorphic function stays holomorphic. -/
theorem fderiv_real_direction_analyticOnNhd {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hf : AnalyticOnNhd ℂ f U) (v : ComplexSpace d) :
    AnalyticOnNhd ℂ (fun x => fderiv ℝ f x v) U := by
  intro x hx
  have hC : AnalyticOnNhd ℂ ((apply ℂ ℂ v) ∘ fderiv ℂ f) U :=
    (apply ℂ ℂ v).comp_analyticOnNhd hf.fderiv
  have hfun : (fun z => fderiv ℂ f z v) = (apply ℂ ℂ v) ∘ fderiv ℂ f := by
    funext z
    rfl
  have hEq : (fun z => fderiv ℝ f z v) =ᶠ[𝓝 x] fun z => fderiv ℂ f z v := by
    filter_upwards [(hf x hx).eventually_analyticAt] with z hz
    have hd : DifferentiableAt ℂ f z := hz.differentiableAt
    rw [hd.fderiv_restrictScalars ℝ, coe_restrictScalars']
  exact (show AnalyticAt ℂ (fun z => fderiv ℂ f z v) x by rw [hfun]; exact hC x hx).congr hEq.symm

theorem coefficientJet_analyticOnNhd {n k : ℕ} (word : List (Fin (n + k)))
    {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)} (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (coefficientJet word f) U := by
  induction word with
  | nil => simpa [coefficientJet] using hf
  | cons j rest ih =>
      by_cases h : j.val < n
      · have hfun : coefficientJet (j :: rest) f =
            fun x => fderiv ℝ (coefficientJet rest f) x (Pi.single ⟨j.val, h⟩ (1 : ℂ)) := by
          funext x
          conv_lhs => unfold coefficientJet
          rw [dite_eq_left h]
        rw [hfun]
        exact fderiv_real_direction_analyticOnNhd ih _
      · have hfun : coefficientJet (j :: rest) f = fun _ => 0 := by
          funext x
          conv_lhs => unfold coefficientJet
          rw [dite_eq_right h]
        rw [hfun]
        exact analyticOnNhd_const

theorem coefficientJet_contDiffOn {n k : ℕ} (word : List (Fin (n + k)))
    {f : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ⊤ f U) :
    ContDiffOn ℝ ⊤ (coefficientJet word f) U := by
  induction word with
  | nil => simpa [coefficientJet] using hf
  | cons j rest ih =>
      by_cases h : j.val < n
      · have hfun : coefficientJet (j :: rest) f =
            fun x => fderiv ℝ (coefficientJet rest f) x (Pi.single ⟨j.val, h⟩ (1 : ℂ)) := by
          funext x
          conv_lhs => unfold coefficientJet
          rw [dite_eq_left h]
        rw [hfun]
        exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const
      · have hfun : coefficientJet (j :: rest) f = fun _ => 0 := by
          funext x
          conv_lhs => unfold coefficientJet
          rw [dite_eq_right h]
        rw [hfun]
        exact contDiffOn_const

theorem complexIndependentJet_real_analyticOnNhd {d : ℕ} {f : ComplexSpace d → ℂ}
    {U : Set (ComplexSpace d)} (hf : AnalyticOnNhd ℂ f U) (word : List (Fin d)) :
    AnalyticOnNhd ℂ (complexIndependentJet (realDirectionSlots word) f) U := by
  induction word with
  | nil => simpa [realDirectionSlots, complexIndependentJet] using hf
  | cons j rest ih =>
      have hfun : complexIndependentJet (realDirectionSlots (j :: rest)) f =
          fun x => fderiv ℝ (complexIndependentJet (realDirectionSlots rest) f) x
            (Pi.single j (1 : ℂ)) := by
        funext x
        simp [realDirectionSlots, complexIndependentJet]
      rw [hfun]
      exact fderiv_real_direction_analyticOnNhd ih _

/-- The jet of a projected ordinary function is the ordinary jet of the projection. -/
theorem coefficientJet_proj {n k : ℕ} (word : List (Fin (n + k)))
    {ψ : ComplexSpace n → ℂ} {U : Set (ComplexSpace n)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ ⊤ ψ U) :
    ∀ {x : ComplexSpace (n + k)}, ordinaryProjection n k x ∈ U →
      complexIndependentJet (realDirectionSlots word) (ψ ∘ ordinaryProjection n k) x =
        coefficientJet word ψ (ordinaryProjection n k x) := by
  induction word with
  | nil =>
      intro x hx
      simp [realDirectionSlots, complexIndependentJet, coefficientJet]
  | cons j rest ih =>
      intro x hx
      let proj := ordinaryProjection n k
      have hnear : complexIndependentJet (realDirectionSlots rest) (ψ ∘ proj) =ᶠ[𝓝 x]
          fun z => coefficientJet rest ψ (proj z) := by
        filter_upwards [proj.continuous.tendsto x (hU.mem_nhds hx)] with z hz
        exact ih hz
      have hdiff : DifferentiableAt ℝ (coefficientJet rest ψ) (proj x) :=
        ((coefficientJet_contDiffOn rest hU hψ).contDiffAt (hU.mem_nhds hx)).differentiableAt
          (by decide)
      have hchain := (hdiff.hasFDerivAt.comp x proj.hasFDerivAt).fderiv
      have hhead : complexIndependentJet (realDirectionSlots (j :: rest)) (ψ ∘ proj) x =
          fderiv ℝ (complexIndependentJet (realDirectionSlots rest) (ψ ∘ proj)) x
            (Pi.single j (1 : ℂ)) := by
        simp [realDirectionSlots, complexIndependentJet]
      have hcomp : (fun z => coefficientJet rest ψ (proj z)) = coefficientJet rest ψ ∘ proj := rfl
      by_cases h : j.val < n
      · let i : Fin n := ⟨j.val, h⟩
        have hj : j = Fin.castAdd k i := by
          apply Fin.ext
          simp [Fin.castAdd, i]
        have hproj : proj (Pi.single j (1 : ℂ)) = Pi.single i (1 : ℂ) := by
          rw [hj]
          exact ordinaryProjection_castAdd i
        rw [hhead, hnear.fderiv_eq, hcomp, hchain, comp_apply, hproj]
        conv_rhs => unfold coefficientJet
        rw [dite_eq_left h]
      · have hproj : proj (Pi.single j (1 : ℂ)) = 0 := ordinaryProjection_free h
        rw [hhead, hnear.fderiv_eq, hcomp, hchain, comp_apply, hproj, map_zero]
        conv_rhs => unfold coefficientJet
        rw [dite_eq_right h]

theorem coefficientJet_germ {n k : ℕ} {b : Space n} {c : ComplexOrdinaryGerm b}
    (word : List (Fin (n + k))) (C : OrdinaryCoefficient n b c) :
    ((fun t : Space n => coefficientJet word C.value (fun j => (t j : ℂ))) : Germ (𝓝 b) ℂ) =
      (coefficientGermJet word c).val := by
  let emb := realEmbedding n
  induction word with
  | nil =>
      simpa [coefficientJet, coefficientGermJet, realEmbedding_apply] using C.coefficient_germ
  | cons j rest ih =>
      by_cases h : j.val < n
      · let i : Fin n := ⟨j.val, h⟩
        let ψ := coefficientJet rest C.value
        have hψ0 : AnalyticAt ℂ ψ (fun j => (b j : ℂ)) :=
          coefficientJet_analyticOnNhd rest C.analytic _ C.contains_germ
        have hψ : AnalyticAt ℂ ψ (emb b) := by
          rw [realEmbedding_apply]
          exact hψ0
        have hgan : AnalyticAt ℝ (ψ ∘ emb) b :=
          (hψ.restrictScalars (𝕜 := ℝ)).compContinuousLinearMap
        have hsub : coefficientGermJet rest c = ofFun (ψ ∘ emb) hgan := by
          apply Subtype.ext
          rw [← ih]
          apply Germ.coe_eq.mpr
          filter_upwards with t
          rw [← realEmbedding_apply n t]
          rfl
        have hb : emb b ∈ C.domain := by
          rw [realEmbedding_apply]
          exact C.contains_germ
        have hpre : emb ⁻¹' C.domain ∈ 𝓝 b :=
          emb.continuous.tendsto b (C.domain_open.mem_nhds hb)
        have hcd : ContDiffOn ℝ ⊤ ψ C.domain :=
          coefficientJet_contDiffOn rest C.domain_open
            ((C.analytic.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace)
        have hslice : (fun t : Space n =>
            coefficientJet (j :: rest) C.value (fun p => (t p : ℂ))) =
            fun t => fderiv ℝ ψ (emb t) (Pi.single i (1 : ℂ)) := by
          funext t
          conv_lhs => unfold coefficientJet
          rw [dite_eq_left h, ← realEmbedding_apply n t]
        have hcons : coefficientGermJet (j :: rest) c =
            directionalDerivative (Pi.single i (1 : ℝ)) (coefficientGermJet rest c) := by
          conv_lhs => unfold coefficientGermJet
          rw [dite_eq_left h]
        rw [hslice, hcons, hsub, directionalDerivative_ofFun]
        apply Germ.coe_eq.mpr
        filter_upwards [hpre] with t ht
        have hdiff : DifferentiableAt ℝ ψ (emb t) :=
          ((hcd.contDiffAt (C.domain_open.mem_nhds ht)).differentiableAt (by decide))
        have hchain := (hdiff.hasFDerivAt.comp t emb.hasFDerivAt).fderiv
        rw [hchain, comp_apply, realEmbedding_single i]
      · rw [show coefficientJet (j :: rest) C.value = fun _ => 0 by
          funext x
          conv_lhs => unfold coefficientJet
          rw [dite_eq_right h], show coefficientGermJet (j :: rest) c = 0 by
          conv_lhs => unfold coefficientGermJet
          rw [dite_eq_right h]]
        rw [ZeroMemClass.coe_zero]
        exact Germ.coe_zero

/-- The differentiated ordinary coefficient uses the same domain. -/
def ordinaryCoefficientJet {n k : ℕ} {b : Space n} {c : ComplexOrdinaryGerm b}
    (word : List (Fin (n + k))) (C : OrdinaryCoefficient n b c) :
    OrdinaryCoefficient n b (coefficientGermJet word c) where
  domain := C.domain
  domain_open := C.domain_open
  contains_germ := C.contains_germ
  value := coefficientJet word C.value
  analytic := coefficientJet_analyticOnNhd word C.analytic
  coefficient_germ := coefficientJet_germ word C

/-- A jet that ignores discarded free coordinates still ignores them. -/
theorem complexIndependentJet_invariant {n k : ℕ} {f : ComplexSpace (n + k) → ℂ}
    {U : Set (ComplexSpace (n + k))} (hU : IsOpen U) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f U)
    (node : Fin k → ℕ) (depth : ℕ)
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
          have hsub : z + (y - x) - y = z - x := by abel
          rw [dist_eq_norm, hsub, ← dist_eq_norm]
          exact hz
        have hzU' : z + (y - x) ∈ U :=
          hby (Metric.ball_subset_ball (min_le_right εx εy) hzball)
        have hkeep : ∀ j : Fin n,
            z (Fin.castAdd k j) = (z + (y - x)) (Fin.castAdd k j) := by
          intro j
          simp [Pi.add_apply, Pi.sub_apply, hordinary j]
        have hkeepf : ∀ j : Fin k, depth ≤ node j →
            z (Fin.natAdd n j) = (z + (y - x)) (Fin.natAdd n j) := by
          intro j hj
          simp [Pi.add_apply, Pi.sub_apply, hfree j hj]
        exact ih z (z + (y - x)) hzU hzU' hkeep hkeepf
      have hdx : DifferentiableAt ℝ g y :=
        ((hsmooth.contDiffAt (hU.mem_nhds hy)).differentiableAt (by decide))
      have hpoint : x + (y - x) = y := by abel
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

theorem derivativeLifted_independentBefore (word : List (Fin (n + k)))
    (g : LiftedFunction Tag (n + k)) (node : Fin k → ℕ) (depth : ℕ)
    (h : g.IndependentBefore node depth) :
    (derivativeLifted word g).IndependentBefore node depth := by
  intro r x y hx hy hordinary hfree
  exact complexIndependentJet_invariant (g.domain_open r) (g.smooth r) node depth
    (fun x y hx hy hordinary hfree => h r x y hx hy hordinary hfree)
    (realDirectionSlots word) x y hx hy hordinary hfree

/-- The atlas of one real-directional derivative. -/
def derivativePacketAtlas (word : List (Fin (n + k))) (C : PacketAtlas Tag F n b) :
    PacketAtlas Tag F n b where
  tree := derivativePacketTree word C.tree
  raw := fun sign α => derivativeLifted word (C.raw sign α)
  raw_independent := fun sign α =>
    derivativeLifted_independentBefore word (C.raw sign α)
      (fun l => (F.freeNode l).val) α.1.val (C.raw_independent sign α)
  central := derivativeLifted word C.central
  central_holomorphic := fun r =>
    complexIndependentJet_real_analyticOnNhd (C.central_holomorphic r) word
  root_coverage := fun sign r x hx => by
    obtain ⟨s⟩ := C.root_coverage sign r x hx
    exact ⟨jetRepresentativeAt s (realDirectionSlots word)⟩
  root_identity := fun sign lift x r s => by
    have hEq : EqOn ((C.raw sign (PacketLabel.root m)).value r.representative)
        (C.central.value s.representative)
        ((C.raw sign (PacketLabel.root m)).domain r.representative ∩
          C.central.domain s.representative) := by
      intro y hy
      exact C.root_identity sign lift y
        ⟨r.representative, hy.1, r.same_lift⟩ ⟨s.representative, hy.2, s.same_lift⟩
    have hopen : IsOpen ((C.raw sign (PacketLabel.root m)).domain r.representative ∩
        C.central.domain s.representative) :=
      ((C.raw sign (PacketLabel.root m)).domain_open r.representative).inter
        (C.central.domain_open s.representative)
    have hjet := complexIndependentJet_eqOn hopen hEq (realDirectionSlots word)
      ⟨r.contains, s.contains⟩
    simpa [derivativeLifted, liftedIndependentJet, RepresentativeAt.value] using hjet
  coefficient := fun sign ν => ordinaryCoefficientJet word (C.coefficient sign ν)
  terminal_identity := fun sign ν r x hx hdom => by
    have hdomOld : (fun j => x (Fin.castAdd k j)) ∈ (C.coefficient sign ν).domain := by
      simpa [ordinaryCoefficientJet] using hdom
    have hxproj : ordinaryProjection n k x ∈ (C.coefficient sign ν).domain := by
      rw [ordinaryProjection_apply]
      exact hdomOld
    have hEq : EqOn ((C.raw sign (PacketLabel.leaf m ν)).value r)
        ((C.coefficient sign ν).value ∘ ordinaryProjection n k)
        ((C.raw sign (PacketLabel.leaf m ν)).domain r ∩
          ordinaryProjection n k ⁻¹' (C.coefficient sign ν).domain) := by
      intro y hy
      have hyproj : (fun j => y (Fin.castAdd k j)) ∈ (C.coefficient sign ν).domain := by
        rw [← ordinaryProjection_apply]
        exact hy.2
      rw [Function.comp_apply, ordinaryProjection_apply]
      exact C.terminal_identity sign ν r y hy.1 hyproj
    have hopen : IsOpen ((C.raw sign (PacketLabel.leaf m ν)).domain r ∩
        ordinaryProjection n k ⁻¹' (C.coefficient sign ν).domain) :=
      ((C.raw sign (PacketLabel.leaf m ν)).domain_open r).inter
        ((C.coefficient sign ν).domain_open.preimage (ordinaryProjection n k).continuous)
    have hjet := complexIndependentJet_eqOn hopen hEq (realDirectionSlots word) ⟨hx, hxproj⟩
    have hchain := coefficientJet_proj word (C.coefficient sign ν).domain_open
      (((C.coefficient sign ν).analytic.restrictScalars (𝕜 := ℝ)).contDiffOn_of_completeSpace)
      hxproj
    have htail : coefficientJet word (C.coefficient sign ν).value (ordinaryProjection n k x) =
        coefficientJet word (C.coefficient sign ν).value (fun j => x (Fin.castAdd k j)) := by
      rw [ordinaryProjection_apply]
    exact (hjet.trans hchain).trans htail
  absent_raw := fun sign j α a ha r x hx => by
    have hEq : EqOn ((C.raw sign (PacketLabel.child j α a)).value r) 0
        ((C.raw sign (PacketLabel.child j α a)).domain r) := by
      intro y hy
      exact C.absent_raw sign j α a ha r y hy
    have hjet := complexIndependentJet_eqOn
      ((C.raw sign (PacketLabel.child j α a)).domain_open r) hEq
      (realDirectionSlots word) hx
    have hzero := congrFun (complexIndependentJet_zero (realDirectionSlots word)) x
    simpa [derivativeLifted, liftedIndependentJet] using hjet.trans hzero

theorem derivativePacketAtlas_central (word : List (Fin (n + k)))
    (C : PacketAtlas Tag F n b) :
    (derivativePacketAtlas word C).central = derivativeLifted word C.central := rfl

/-- A real jet of a complex-valued function of a real point. -/
def complexRealJet {d : ℕ} : List (Fin d) → (Space d → ℂ) → Space d → ℂ
  | [], f => f
  | j :: rest, f =>
      fun x => fderiv ℝ (complexRealJet rest f) x (Pi.single j (1 : ℝ))

theorem complexRealJet_contDiffOn {d : ℕ} {U : Set (Space d)} (hU : IsOpen U)
    (word : List (Fin d)) {f : Space d → ℂ} (hf : ContDiffOn ℝ ⊤ f U) :
    ContDiffOn ℝ ⊤ (complexRealJet word f) U := by
  induction word with
  | nil => simpa [complexRealJet] using hf
  | cons j rest ih =>
      rw [complexRealJet]
      exact (ih.fderiv_of_isOpen hU (by simp)).clm_apply contDiffOn_const

theorem complexRealJet_analyticOnNhd {d : ℕ} {f : Space d → ℂ} {U : Set (Space d)}
    (hf : AnalyticOnNhd ℝ f U) (word : List (Fin d)) :
    AnalyticOnNhd ℝ (complexRealJet word f) U := by
  induction word with
  | nil => simpa [complexRealJet] using hf
  | cons j rest ih =>
      have hderiv : AnalyticOnNhd ℝ (fderiv ℝ (complexRealJet rest f)) U := ih.fderiv
      have happly := (apply ℝ ℂ (Pi.single j (1 : ℝ))).comp_analyticOnNhd hderiv
      have hfun : complexRealJet (j :: rest) f =
          (apply ℝ ℂ (Pi.single j (1 : ℝ))) ∘ fderiv ℝ (complexRealJet rest f) := by
        funext x
        rfl
      simpa [hfun] using happly

/-- A complex derivative along the real embedding, with both sides complex-valued. -/
theorem fderiv_along_real_complex {d : ℕ} {f : ComplexSpace d → ℂ} {g : Space d → ℂ}
    {x : Space d} (j : Fin d)
    (hf : DifferentiableAt ℝ f (fun t => (x t : ℂ)))
    (_hg : DifferentiableAt ℝ g x)
    (h : (fun y => f (fun t => (y t : ℂ))) =ᶠ[𝓝 x] g) :
    fderiv ℝ f (fun t => (x t : ℂ)) (Pi.single j (1 : ℂ)) =
      fderiv ℝ g x (Pi.single j (1 : ℝ)) := by
  let emb : Space d →L[ℝ] ComplexSpace d := realEmbedding d
  have hembeq : ∀ y, emb y = fun t => (y t : ℂ) := realEmbedding_apply d
  have hsame : (fun y => f (emb y)) =ᶠ[𝓝 x] fun y => f (fun t => (y t : ℂ)) := by
    filter_upwards with y
    rw [hembeq y]
  have hnear := hsame.trans h
  have hchain := (hf.hasFDerivAt.comp x emb.hasFDerivAt).fderiv
  have hsingle : emb (Pi.single j (1 : ℝ)) = Pi.single j (1 : ℂ) := realEmbedding_single j
  have hcomp : (fun y => f (emb y)) = f ∘ emb := rfl
  have hmove : fderiv ℝ f (fun t => (x t : ℂ)) (Pi.single j (1 : ℂ)) =
      fderiv ℝ (fun y => f (emb y)) x (Pi.single j (1 : ℝ)) := by
    rw [hcomp, hchain, comp_apply, hsingle]
  rw [hmove, hnear.fderiv_eq]

theorem coreRealCentral_value_eventuallyEq (C : PacketCore Tag F n b)
    {x : Space (n + k)} (hx : x ∈ C.realDomain) :
    (fun y => C.central.value (C.realCentral x hx).representative (fun j => (y j : ℂ))) =ᶠ[𝓝 x]
      C.realFunction := by
  let r := C.realCentral x hx
  obtain ⟨U, hUopen, hxU, hU⟩ := C.realLift_locally_fixed x hx
  have hcont : Continuous (fun y : Space (n + k) => fun j => (y j : ℂ)) :=
    continuous_pi fun j => Complex.continuous_ofReal.comp (continuous_apply j)
  have hpre : (fun y : Space (n + k) => fun j => (y j : ℂ)) ⁻¹'
      C.central.domain r.representative ∈ 𝓝 x :=
    hcont.tendsto x ((C.central.domain_open r.representative).mem_nhds r.contains)
  filter_upwards [hpre, hUopen.mem_nhds hxU] with y hyPre hyU
  have hy : y ∈ C.realDomain := (hU y hyU).1
  have hlift : C.realLift y = C.realLift x := (hU y hyU).2
  let s := C.realCentral y hy
  have htag : C.central.tag r.representative = C.central.tag s.representative := by
    rw [r.same_lift, s.same_lift, hlift]
  have hov := C.central.overlap r.representative s.representative htag ⟨hyPre, s.contains⟩
  have hid := C.realFunction_identity y hy
  unfold RepresentativeAt.value at hid
  rw [hov]
  exact hid

/-- Near a real point, every fixed real derivative of the central agrees with
the real jet of the core's real value. -/
theorem coreDerivativeReal_eventuallyEq (C : PacketCore Tag F n b)
    (word : List (Fin (n + k))) {x : Space (n + k)} (hx : x ∈ C.realDomain) :
    (fun y => (derivativeLifted word C.central).value
        (C.realCentral x hx).representative (fun t => (y t : ℂ))) =ᶠ[𝓝 x]
      fun y => complexRealJet word C.realFunction y := by
  induction word with
  | nil =>
      simpa [derivativeLifted, liftedIndependentJet, realDirectionSlots, complexIndependentJet,
        complexRealJet] using coreRealCentral_value_eventuallyEq C hx
  | cons j rest ih =>
      let r := C.realCentral x hx
      let f := (derivativeLifted rest C.central).value r.representative
      let g := complexRealJet rest C.realFunction
      have hL : ∀ y : Space (n + k),
          (derivativeLifted (j :: rest) C.central).value r.representative (fun t => (y t : ℂ)) =
            fderiv ℝ f (fun t => (y t : ℂ)) (Pi.single j (1 : ℂ)) := by
        intro y
        simp [derivativeLifted, liftedIndependentJet, realDirectionSlots, complexIndependentJet, f]
      have hR : ∀ y : Space (n + k),
          complexRealJet (j :: rest) C.realFunction y =
            fderiv ℝ g y (Pi.single j (1 : ℝ)) := by
        intro y
        rfl
      have hsmoothF : ContDiffOn ℝ (⊤ : ℕ∞) f (C.central.domain r.representative) :=
        independentJet_smooth (C.central.domain_open r.representative)
          (C.central.smooth r.representative) (realDirectionSlots rest)
      have hvalue : ContDiffOn ℝ ⊤ C.realFunction C.realDomain :=
        C.realFunction_analytic.contDiffOn_of_completeSpace
      have hsmoothG : ContDiffOn ℝ ⊤ g C.realDomain :=
        complexRealJet_contDiffOn C.realDomain_open rest hvalue
      have hcont : Continuous (fun y : Space (n + k) => fun t => (y t : ℂ)) :=
        continuous_pi fun t => Complex.continuous_ofReal.comp (continuous_apply t)
      have hpreF : (fun y : Space (n + k) => fun t => (y t : ℂ)) ⁻¹'
          C.central.domain r.representative ∈ 𝓝 x :=
        hcont.tendsto x ((C.central.domain_open r.representative).mem_nhds r.contains)
      filter_upwards [ih.eventuallyEq_nhds, hpreF, C.realDomain_open.mem_nhds hx] with y hnear hyF hyG
      have hdiffF : DifferentiableAt ℝ f (fun t => (y t : ℂ)) :=
        ((hsmoothF.contDiffAt
          ((C.central.domain_open r.representative).mem_nhds hyF)).differentiableAt (by decide))
      have hdiffG : DifferentiableAt ℝ g y :=
        ((hsmoothG.contDiffAt (C.realDomain_open.mem_nhds hyG)).differentiableAt (by decide))
      rw [hL y, hR y]
      exact fderiv_along_real_complex j hdiffF hdiffG hnear

/-- The packet core of one real-directional derivative. Flag carriers stay
with the original core. -/
def derivativePacketCore (word : List (Fin (n + k))) (C : PacketCore Tag F n b) :
    PacketCore Tag F n b where
  toPacketAtlas := derivativePacketAtlas word C.toPacketAtlas
  PrimitiveLift := C.PrimitiveLift
  primitiveLift := C.primitiveLift
  backgroundAtlas := C.backgroundAtlas
  background_positive := C.background_positive
  background_nonnegative_children := C.background_nonnegative_children
  background := C.background
  background_raw_identity := C.background_raw_identity
  background_independent := C.background_independent
  logarithm := C.logarithm
  flag_identity := C.flag_identity
  firstBand := C.firstBand
  firstBand_zero := C.firstBand_zero
  realDomain := C.realDomain
  realDomain_open := C.realDomain_open
  ordinaryDomain := C.ordinaryDomain
  ordinaryDomain_open := C.ordinaryDomain_open
  ordinary_contains := C.ordinary_contains
  freeDomain := C.freeDomain
  freeDomain_open := C.freeDomain_open
  real_domain_product := C.real_domain_product
  realLift := C.realLift
  realLift_locally_fixed := C.realLift_locally_fixed
  realCentral := fun x hx => jetRepresentativeAt (C.realCentral x hx) (realDirectionSlots word)
  realRawRoot := fun sign x hx => by
    obtain ⟨s⟩ := C.realRawRoot sign x hx
    exact ⟨jetRepresentativeAt s (realDirectionSlots word)⟩
  realFunction := complexRealJet word C.realFunction
  realFunction_analytic := complexRealJet_analyticOnNhd C.realFunction_analytic word
  realFunction_identity := fun x hx =>
    (coreDerivativeReal_eventuallyEq C word hx).self_of_nhds
  realLogarithm := C.realLogarithm
  realBackground := C.realBackground
  realScaleFunction := C.realScaleFunction
  realScale_analytic := C.realScale_analytic
  realScale_identity := C.realScale_identity
  realBackgroundFunction := C.realBackgroundFunction
  realBackground_analytic := C.realBackground_analytic
  realBackground_identity := C.realBackground_identity
  real_logarithm_values := C.real_logarithm_values
  real_background_values := C.real_background_values
  real_background_bounded := C.real_background_bounded
  Cutoff := C.Cutoff
  cutoff := C.cutoff
  cutoff_real := C.cutoff_real

theorem derivativePacketCore_central (word : List (Fin (n + k))) (C : PacketCore Tag F n b) :
    (derivativePacketCore word C).central = derivativeLifted word C.central := rfl

theorem derivativePacketCore_realFunction (word : List (Fin (n + k)))
    (C : PacketCore Tag F n b) (x : Space (n + k)) :
    (derivativePacketCore word C).realFunction x = complexRealJet word C.realFunction x := rfl

#print axioms coefficientGermJet_zero
#print axioms derivativePacketTree
#print axioms derivativeLifted_independentBefore
#print axioms complexIndependentJet_real_analyticOnNhd
#print axioms ordinaryCoefficientJet
#print axioms derivativePacketAtlas
#print axioms derivativePacketCore
#print axioms coreDerivativeReal_eventuallyEq
#print axioms derivativePacketCore_central
#print axioms derivativePacketCore_realFunction

end Hilbert16.PacketDesign
