import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Order.Fin.Basic
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.JoinEnvelope
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.LateralGluing
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RateDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic.RootLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CollarDefects
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CoupledCover
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.CoupledRegions
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerGluings
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.RawLogarithms
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.SeamExtension
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.Cauchy
import Hilbert16.Separation.Maximum
/-!
# Inner Lateral Glue

Source: 03-separation.tex:270–294,321–433,450–472.
-/

noncomputable section

open Set Filter MeasureTheory Hilbert16.Blueprint Hilbert16.Separation Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open scoped Topology BigOperators

namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- inner collar lower monotone. -/
theorem inner_collar_lower_monotone {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) {j l : Fin m} (hjl : j ≤ l) :
    (geometry.room sign j).good u - (geometry.room sign j).collarWidth u ≤
      (geometry.room sign l).good u - (geometry.room sign l).collarWidth u := by
  rcases eq_or_lt_of_le hjl with rfl | h
  · rfl
  · have hsep := collar_edges_separated geometry sign hu h
    have hs : (geometry.room sign j).start < u := by rwa [geometry.common_start]
    have hw := (geometry.room sign j).collar_positive u hs
    linarith

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- inner collar upper monotone. -/
theorem inner_collar_upper_monotone {P : FreePath F}
    (geometry : AngularGeometry P) (sign : Bool) {u : ℝ}
    (hu : geometry.commonStart < u) {j l : Fin m} (hjl : j ≤ l) :
    (geometry.room sign j).good u + (geometry.room sign j).collarWidth u ≤
      (geometry.room sign l).good u + (geometry.room sign l).collarWidth u := by
  rcases eq_or_lt_of_le hjl with rfl | h
  · rfl
  · have hsep := collar_edges_separated geometry sign hu h
    have hs : (geometry.room sign l).start < u := by rwa [geometry.common_start]
    have hw := (geometry.room sign l).collar_positive u hs
    linarith

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- innerJoinSequence on closed piece. -/
theorem innerJoinSequence_on_closed_piece (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {q : Fin m} (hq : q ≤ p) {j : Fin m} {z : ℂ}
    (hz : z ∈ coupledClosedInterior (A.test i).geometry sign j q) (a : Fin q.val) :
    (fun w => innerJoinSequence G i sign q hq w a.val) =ᶠ[𝓝 z]
      (fun _ => if a.val < j.val then 1 else 0) := by
  let s : Fin m := ⟨a.val, a.isLt.trans q.isLt⟩
  have hsq : s < q := a.isLt
  have hsp : s < p := lt_of_lt_of_le hsq hq
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1.1
  have hs : ((A.test i).geometry.room sign s).start < z.re := by
    rwa [(A.test i).geometry.common_start]
  have hw := ((A.test i).geometry.room sign s).collar_positive z.re hs
  by_cases haj : a.val < j.val
  · have hjpos : 0 < j.val := by omega
    let prev : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩
    have hspre : s ≤ prev := by change a.val ≤ j.val - 1; omega
    have hmono := inner_collar_upper_monotone (A.test i).geometry sign hstart hspre
    have hbound := hz.2.1 hjpos
    have hbuffer : ((A.test i).geometry.room sign s).good z.re +
        ((A.test i).geometry.room sign s).collarWidth z.re / 2 < signedHeight sign z := by
      change ((A.test i).geometry.room sign prev).good z.re +
        ((A.test i).geometry.room sign prev).collarWidth z.re ≤ signedHeight sign z at hbound
      linarith
    simpa only [innerJoinSequence, dite_eq_left a.isLt, ite_eq_left haj, s] using
      extendedJoinCutoff_eventuallyEq_one G hsp hstart hbuffer
  · have hjs : j ≤ s := le_of_not_gt haj
    have hjq : j < q := hjs.trans_lt hsq
    have hmono := inner_collar_lower_monotone (A.test i).geometry sign hstart hjs
    have hbound := hz.2.2 hjq
    have hbuffer : signedHeight sign z < ((A.test i).geometry.room sign s).good z.re -
        ((A.test i).geometry.room sign s).collarWidth z.re / 2 := by linarith
    simpa only [innerJoinSequence, dite_eq_left a.isLt, ite_eq_right haj, s] using
      extendedJoinCutoff_eventuallyEq_zero G hsp hstart hbuffer

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- innerLateralGlue closed. -/
theorem innerLateralGlue_closed (G : CoupledFamily A E p ell) {i : ι} {sign : Bool}
    {q : Fin m} (hq : q ≤ p) (v : Fin m → ℂ → ℂ) {j : Fin m} (hjq : j ≤ q) {z : ℂ}
    (hz : z ∈ coupledClosedInterior (A.test i).geometry sign j q) :
    innerLateralGlue G i sign q hq v =ᶠ[𝓝 z] v j := by
  have hprofiles := eventually_all.mpr (innerJoinSequence_on_closed_piece G hq hz)
  filter_upwards [hprofiles] with w hw
  have hprevious : 0 < j.val → innerJoinSequence G i sign q hq w (j.val - 1) = 1 := by
    intro hjpos
    have hq' : j.val - 1 < q.val := by change j.val ≤ q.val at hjq; omega
    simpa only [ite_eq_left (show j.val - 1 < j.val by omega)] using hw ⟨j.val - 1, hq'⟩
  have hzero : ∀ a, j.val ≤ a → a < q.val → innerJoinSequence G i sign q hq w a = 0 := by
    intro a hja haq
    simpa only [ite_eq_right (not_lt.mpr hja)] using hw ⟨a, haq⟩
  have h := successiveInterpolation_on_piece (fun a => if h : a < m then v ⟨a, h⟩ w else 0)
    (innerJoinSequence G i sign q hq w) hjq hprevious hzero
  simpa only [innerLateralGlue, dite_eq_left j.isLt] using h

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- innerJoinSequence on collar. -/
theorem innerJoinSequence_on_collar (G : CoupledFamily A E p ell)
    {i : ι} {sign : Bool} {q : Fin m} (hq : q ≤ p) {j : Fin m} (hj : j < q) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).collar) (a : Fin q.val) :
    (fun w => innerJoinSequence G i sign q hq w a.val) =ᶠ[𝓝 z]
      (fun w => if a.val < j.val then 1 else if a.val = j.val then
        ((G.packet i sign).joinRule j (lt_of_lt_of_le hj hq)).value w else 0) := by
  let s : Fin m := ⟨a.val, a.isLt.trans q.isLt⟩
  have hsq : s < q := a.isLt
  have hsp : s < p := lt_of_lt_of_le hsq hq
  have hstart : (A.test i).geometry.commonStart < z.re := by
    simpa only [(A.test i).geometry.common_start] using hz.1.1
  have hs : ((A.test i).geometry.room sign s).start < z.re := by
    rwa [(A.test i).geometry.common_start]
  have hw := ((A.test i).geometry.room sign s).collar_positive z.re hs
  obtain ⟨hlow, hhigh⟩ := abs_lt.mp hz.2
  by_cases haj : a.val < j.val
  · have hsep := collar_edges_separated (A.test i).geometry sign hstart (show s < j from haj)
    have hbuffer : ((A.test i).geometry.room sign s).good z.re +
        ((A.test i).geometry.room sign s).collarWidth z.re / 2 < signedHeight sign z := by linarith
    simpa only [innerJoinSequence, dite_eq_left a.isLt, ite_eq_left haj, s] using
      extendedJoinCutoff_eventuallyEq_one G hsp hstart hbuffer
  · by_cases heq : a.val = j.val
    · have hindex : (⟨a.val, a.isLt.trans q.isLt⟩ : Fin m) = j := Fin.ext heq
      simpa only [innerJoinSequence, dite_eq_left a.isLt, ite_eq_right haj,
        ite_eq_left heq, hindex] using
        extendedJoinCutoff_eventuallyEq_on_collar G (lt_of_lt_of_le hj hq) hz
    · have hjs : j < s := by change j.val < a.val; omega
      have hsep := collar_edges_separated (A.test i).geometry sign hstart hjs
      have hbuffer : signedHeight sign z < ((A.test i).geometry.room sign s).good z.re -
          ((A.test i).geometry.room sign s).collarWidth z.re / 2 := by linarith
      simpa only [innerJoinSequence, dite_eq_left a.isLt, ite_eq_right haj,
        ite_eq_right heq, s] using extendedJoinCutoff_eventuallyEq_zero G hsp hstart hbuffer

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- innerLateralGlue collar. -/
theorem innerLateralGlue_collar (G : CoupledFamily A E p ell) {i : ι} {sign : Bool}
    {q : Fin m} (hq : q ≤ p) (v : Fin m → ℂ → ℂ) {j : Fin m} (hj : j < q) {z : ℂ}
    (hz : z ∈ ((A.test i).geometry.room sign j).collar) :
    innerLateralGlue G i sign q hq v =ᶠ[𝓝 z] (fun w =>
      (1 - ((G.packet i sign).joinRule j (lt_of_lt_of_le hj hq)).value w) * v j w +
      ((G.packet i sign).joinRule j (lt_of_lt_of_le hj hq)).value w *
        v ⟨j.val + 1, by omega⟩ w) := by
  have hprofiles := eventually_all.mpr (innerJoinSequence_on_collar G hq hj hz)
  filter_upwards [hprofiles] with w hw
  have hprevious : 0 < j.val → innerJoinSequence G i sign q hq w (j.val - 1) = 1 := by
    intro hjpos
    have hq' : j.val - 1 < q.val := by change j.val < q.val at hj; omega
    simpa only [ite_eq_left (show j.val - 1 < j.val by omega)] using hw ⟨j.val - 1, hq'⟩
  have hzero : ∀ a, j.val < a → a < q.val → innerJoinSequence G i sign q hq w a = 0 := by
    intro a hja haq
    simpa only [ite_eq_right (not_lt.mpr hja.le), ite_eq_right (ne_of_gt hja)] using hw ⟨a, haq⟩
  have hχ : innerJoinSequence G i sign q hq w j.val =
      ((G.packet i sign).joinRule j (lt_of_lt_of_le hj hq)).value w := by
    simpa only [lt_self_iff_false, ite_false, ite_eq_left rfl, ite_true] using hw ⟨j.val, hj⟩
  have h := successiveInterpolation_on_join (fun a => if h : a < m then v ⟨a, h⟩ w else 0)
    (innerJoinSequence G i sign q hq w) hj hprevious hzero
  have hjnext : j.val + 1 < m := by have := q.isLt; change j.val < q.val at hj; omega
  simpa only [innerLateralGlue, hχ, dite_eq_left j.isLt, dite_eq_left hjnext] using h

end

section

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

/-- On one lateral side the level-`q` gluing is the band function near every
closed pure piece and the two-piece interpolation near every open collar of a
join `j < q`; with smooth band functions it is smooth on the level-`q` coupled
domain. -/
theorem innerLateralGlue_local (G : CoupledFamily A E p ell) (i : ι) (sign : Bool)
    (q : Fin m) (hq : q ≤ p) (v : Fin m → ℂ → ℂ) :
    (∀ (j : Fin m), j ≤ q → ∀ z,
      z ∈ coupledClosedInterior (A.test i).geometry sign j q →
        innerLateralGlue G i sign q hq v =ᶠ[𝓝 z] v j) ∧
    (∀ (j : Fin m) (hj : j < q) z,
      z ∈ ((A.test i).geometry.room sign j).collar →
        innerLateralGlue G i sign q hq v =ᶠ[𝓝 z] (fun w =>
          (1 - ((G.packet i sign).joinRule j (lt_of_lt_of_le hj hq)).value w) * v j w +
          ((G.packet i sign).joinRule j (lt_of_lt_of_le hj hq)).value w *
            v ⟨j.val + 1, by omega⟩ w)) ∧
    ((∀ j, ContDiffOn ℝ 1 (v j) ((A.test i).geometry.determination sign j).domain) →
      ContDiffOn ℝ 1 (innerLateralGlue G i sign q hq v)
        (coupledDomain (A.test i).geometry sign q)) := by
  refine ⟨fun j hjq z hz => innerLateralGlue_closed G hq v hjq hz,
    fun j hj z hz => innerLateralGlue_collar G hq v hj hz, ?_⟩
  intro hv z hz
  rcases coupled_domain_closed_cover (A.test i).geometry sign q z hz with
    ⟨j, hjq, hpiece⟩ | ⟨j, hj, hcollar⟩
  · have hdom := (A.test i).geometry.domain_inside sign j hpiece.1
    have hvj := (hv j).contDiffAt
      (((A.test i).geometry.determination sign j).domain_open.mem_nhds hdom)
    exact (hvj.congr_of_eventuallyEq (innerLateralGlue_closed G hq v hjq hpiece)).contDiffWithinAt
  · have hjnext : j.val + 1 < m := by have := q.isLt; change j.val < q.val at hj; omega
    let next : Fin m := ⟨j.val + 1, hjnext⟩
    have hnext := (collar_inward_next (A.test i).geometry hjnext hcollar).1
    have ha := (hv j).contDiffAt (((A.test i).geometry.determination sign j).domain_open.mem_nhds
      ((A.test i).geometry.domain_inside sign j hcollar.1))
    have hb := (hv next).contDiffAt
      (((A.test i).geometry.determination sign next).domain_open.mem_nhds
        ((A.test i).geometry.domain_inside sign next hnext))
    have hχ := (((G.packet i sign).joinRule j (lt_of_lt_of_le hj hq)).smooth.contDiffAt
      ((inner_collar_isOpen (A.test i).geometry sign j hjnext).mem_nhds hcollar)).of_le
        (show ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) by exact_mod_cast le_top)
    have hmodel : ContDiffAt ℝ 1 (fun w =>
        (1 - ((G.packet i sign).joinRule j (lt_of_lt_of_le hj hq)).value w) * v j w +
        ((G.packet i sign).joinRule j (lt_of_lt_of_le hj hq)).value w * v next w) z :=
      ((contDiffAt_const.sub hχ).mul ha).add (hχ.mul hb)
    exact (hmodel.congr_of_eventuallyEq (innerLateralGlue_collar G hq v hj hcollar)).contDiffWithinAt

end

end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
