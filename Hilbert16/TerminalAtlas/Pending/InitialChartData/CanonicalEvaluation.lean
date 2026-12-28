import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.ActualSourceFormulas
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.Pending.InitialChartData.RawEvaluation
/-! # Canonical ordinary background jets at retained flag lifts -/

noncomputable section

namespace Hilbert16.TerminalAtlas.InitialChartData

open Set Filter Hilbert16.Blueprint Hilbert16.OneRateLayers
open scoped Topology

variable {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : RealFlagCoordinates F n b} {hm : 0 < m} {E : FlagChartExtension C}
  {V : Set (Space k)} {hV : IsOpen V} {hVsub : V ⊆ C.freeDomain}

/-- Every retained background evaluation reads the same ordinary source jet. -/
theorem background_jet_eq {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T)
    (sign : Bool) (j l : Fin m) (word : List (ComplexDerivativeSlot (n + k)))
    {z : ℂ} (hz : z ∈ (T.geometry.room sign j).domain) :
    (seed.background sign j l).jet word z = complexIndependentJet word
      (fun x => E.background (complexOrdinaryPart x) l) (T.input z) := by
  obtain ⟨W, r, _, hzW, _, hrep⟩ :=
    (seed.background sign j l).locally_represented z hz
  rw [(hrep z ⟨hzW, hz⟩).2 word]
  have hv : (flagBackgroundRaw E l ⟨j.castSucc, 0⟩).value r =
      fun x => E.background (complexOrdinaryPart x) l := by
    funext x
    exact FlagRawJet.flagBackgroundRaw_zero l j.castSucc r x
  exact congrArg (fun f : ComplexSpace (n + k) → ℂ =>
    complexIndependentJet word f (T.input z)) hv

/-- Choose the actual ordinary chart jets also outside their owning band,
retaining the input flag lifts and all logarithm determinations. -/
def canonicalFlagEvaluation {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T) :
    PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T :=
  { seed with
    background := fun sign j l =>
      { lift := seed.lift sign j
        jet := fun word z => complexIndependentJet word
          (fun x => E.background (complexOrdinaryPart x) l) (T.input z)
        locally_represented := fun z hz => by
          obtain ⟨W, r, hW, hzW, htag, hrep⟩ :=
            (seed.background sign j l).locally_represented z hz
          refine ⟨W, r, hW, hzW, ?_, fun w hw => ⟨(hrep w hw).1, fun word => ?_⟩⟩
          · rw [htag, seed.background_lift]
          · have hv : (flagBackgroundRaw E l ⟨j.castSucc, 0⟩).value r =
                fun x => E.background (complexOrdinaryPart x) l := by
              funext x
              exact FlagRawJet.flagBackgroundRaw_zero l j.castSucc r x
            rw [← hv]
            rfl }
    background_lift := fun _ _ _ => rfl
    background_identity := fun sign j l z hz => by
      change E.background (complexOrdinaryPart (T.input z)) l = _
      simpa only [complexIndependentJet] using
        (background_jet_eq seed sign j l [] hz).symm.trans
          (seed.background_identity sign j l z hz) }

/-- Evaluate the fixed atlas at the retained lifts, with canonical background
jets on every ordinary chart input. -/
def canonicalEvaluation {R : PacketRequest m n k b} (T : PacketTest F n b R)
    (hchart : R.ordinary.larger ⊆ E.domain)
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T) :
    PacketEvaluation (initialChartCore C hm E V hV hVsub) T :=
  let flag := canonicalFlagEvaluation seed
  flag.extend (initialChartRetainedRawEvaluation T hchart flag)

/-- The canonical backgrounds are the same ordinary jets in every band. -/
theorem canonicalEvaluation_background {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (hchart : R.ordinary.larger ⊆ E.domain)
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T)
    (sign : Bool) (j l : Fin m) (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((canonicalEvaluation T hchart seed).background sign j l).jet word z =
      complexIndependentJet word (fun x => E.background (complexOrdinaryPart x) l)
        (T.input z) := rfl

/-- The canonical background raws are either the ordinary chart jet or zero,
according to the fixed prefix. This holds at terminal labels too. -/
theorem canonicalEvaluation_backgroundRaw {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (hchart : R.ordinary.larger ⊆ E.domain)
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T)
    (l : Fin m) (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ((canonicalEvaluation T hchart seed).backgroundRaw l sign α).jet word z =
      if α.2 = 0 then complexIndependentJet word
        (fun x => E.background (complexOrdinaryPart x) l) (T.input z) else 0 := by
  classical
  change complexIndependentJet word
    (fun x => if α.2 = 0 then E.background (complexOrdinaryPart x) l else 0) (T.input z) = _
  by_cases hα : α.2 = 0
  · simp only [hα, ite_true]
  · simp only [hα, ite_false]
    exact congrFun (complexIndependentJet_zero word) (T.input z)

/-- The selected raw domains are the entire input plane. -/
theorem canonicalEvaluation_domain {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (hchart : R.ordinary.larger ⊆ E.domain)
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T)
    (sign : Bool) (α : PacketLabel m) :
    (canonicalEvaluation T hchart seed).domain sign α = univ := rfl

/-- Every background raw label is defined over every band in the fitted chart. -/
theorem canonicalEvaluation_backgroundRaw_domain {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (hchart : R.ordinary.larger ⊆ E.domain)
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T)
    (l : Fin m) (sign : Bool) (α : PacketLabel m) (roomSign : Bool) (j : Fin m) :
    (T.geometry.room roomSign j).domain ⊆
      (canonicalEvaluation T hchart seed).backgroundRawDomain l sign α := by
  intro z hz
  change z ∈ T.ordinary.domain ∩ T.ordinary.value ⁻¹' E.domain
  exact ⟨(T.room_ordinary_range hz).1,
    hchart (T.room_ordinary_range hz).2⟩

/-- A constant source has only its zeroth independent jet. -/
theorem complexIndependentJet_const_eq {d : ℕ}
    (word : List (ComplexDerivativeSlot d)) (c : ℂ) :
    complexIndependentJet word (fun _ : ComplexSpace d => c) =
      if word = [] then (fun _ => c) else (fun _ => (0 : ℂ)) := by
  induction word with
  | nil => simp [complexIndependentJet]
  | cons slot rest ih =>
      funext x
      simp only [complexIndependentJet, List.cons_ne_nil, ↓reduceIte]
      rw [ih]
      by_cases h : rest = [] <;> simp [h, fderiv_const_apply]

/-- Every main raw jet of the constant atlas has norm at most one. -/
theorem canonicalEvaluation_raw_bound {R : PacketRequest m n k b}
    (T : PacketTest F n b R) (hchart : R.ordinary.larger ⊆ E.domain)
    (seed : PacketFlagEvaluation (initialChartCore C hm E V hV hVsub) T)
    (sign : Bool) (α : PacketLabel m)
    (word : List (ComplexDerivativeSlot (n + k))) (z : ℂ) :
    ‖((canonicalEvaluation T hchart seed).raw sign α).jet word z‖ ≤ 1 := by
  classical
  change ‖complexIndependentJet word
    (fun _ : ComplexSpace (n + k) => if α.2 = 0 then (1 : ℂ) else 0) (T.input z)‖ ≤ 1
  rw [complexIndependentJet_const_eq]
  by_cases hw : word = [] <;> by_cases hα : α.2 = 0 <;> simp [hw, hα]

end Hilbert16.TerminalAtlas.InitialChartData
