import Mathlib.Data.List.OfFn
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.NearJets
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.TaylorAtoms.AmbientJet
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaResult
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.PositiveWords
import Hilbert16.CleanRoom.RawFormation
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.ReverseValue
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.RoomNear
import Hilbert16.CleanRoom.RoomSlices
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StrictJets
import Hilbert16.CleanRoom.StrictSegment
import Hilbert16.CleanRoom.TrackedRegime
import Hilbert16.CleanRoom.WidthDerivative
import Hilbert16.CleanRoom.WidthEquation
import Hilbert16.CleanRoom.WidthFormation
import Hilbert16.EliminationCharts.FullReplayJets
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
/-! # All-order strict width decay along admitted physical inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.EliminationCharts
open scoped Topology

variable {T Tag : Type} {m k n M K N d : ℕ} {F : FlagSignature m k} {b : Space n}
  {G : FlagSignature M K} {c : Space N}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {Y : Fin (d+1) → RealPacketField Tag G N c}
  {B : PacketRegimeWitness (Y 0).core} {x : ℕ → Space (N+K)} {s : ℕ → ℕ}

set_option maxHeartbeats 2000000 in
/-- Every finite derivative order of a strict operand tends to zero
at an admitted tracking sequence. The finitely many coordinate words
of that order control the operator norm. -/
theorem StageHistory.strict_jets_tracking (H : StageHistory source Y B)
    (f : PacketFormula (d+1) N M K) (ok : (H.packet f).isSome)
    (strict : PacketFormula.StrictArray ((H.packet f).get ok))
    (tr : Tracks B.point c x s) (inside : ∀ᶠ i in atTop, x i ∈ (Y 0).core.realDomain)
    (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, AnalyticAt ℝ (H.value f) (x i) ∧
      ‖iteratedFDeriv ℝ q (H.value f) (x i)‖ ≤ ε := by
  let D := ((N+K : ℕ) : ℝ)
  let a := ε / (D^q+1)
  have ha : 0 < a := by unfold a D; positivity
  have pay : D^q * a ≤ ε := by
    unfold a
    rw [← mul_div_assoc,div_le_iff₀ (by unfold D; positivity)]
    linarith
  have st : ∀ sign ν, (((H.packet f).get ok).core.tree.array sign).coeff ν ≠ 0 → 0 < ν :=
    fun sign ν ne => not_le.mp fun le => ne (strict sign ν le)
  have free : ∀ᶠ i in atTop, x i ∈ frozenSlice (id : Fin K → Fin K) x i :=
    Eventually.of_forall fun i => frozenSlice_anchor _ _ i
  have near : Tendsto (fun i => x i-x i) atTop (𝓝 0) := by simp
  have each (word : Fin q → Fin (N+K)) :
      ∀ᶠ i in atTop, |ambientJet (List.ofFn word) (H.value f) (x i)| ≤ a := by
    obtain ⟨cut,r,hr,deriv⟩ := H.jets_small_on_field f ok strict.positive st (List.ofFn word) 1 a ha
    obtain ⟨t,ht,dom⟩ := room_of_restriction cut B 1
    filter_upwards [tr.segment_near inside free near hr,tr.segment_near inside free near ht,
      tr.1.eventually dom,tr.1.eventually deriv] with i h₁ h₂ hi hd
    have mem := left_mem_segment ℝ (x i) (x i)
    obtain ⟨h,ord,close⟩ := h₂ (x i) mem
    exact hd (x i) (hi (x i) h ord close) (h₁ (x i) mem).2.1 close
  obtain ⟨r,hr,dom⟩ := room_of_restriction (H.packet_result _ (Option.some_get ok).symm).1 B 1
  filter_upwards [tr.segment_near inside free near hr,tr.1.eventually dom,Filter.eventually_all.mpr each]
    with i hi chart hj
  obtain ⟨mem,ord,close⟩ := hi (x i) (left_mem_segment ℝ _ _)
  have analytic := H.analytic_on_room f ok (x i) (chart (x i) mem ord close)
  refine ⟨analytic,(norm_iteratedFDeriv_le_words analytic q a ha.le ?_).trans pay⟩
  intro word len
  subst q
  rw [← List.ofFn_get word]
  exact hj word.get

namespace Width

variable {I : Endpoint source} {w : StageWidth I}

/-- Every positive derivative of the actual regular width is small
at the tracked physical points, including derivatives in the old
transverse direction. -/
theorem Regular.jets_tracking (reg : w.Regular I) (calculus : Packages.FormulaPacketClosure source)
    {x : ℕ → Space (I.n+I.k)} {s : ℕ → ℕ}
    (tr : Tracks I.anchors.point I.b x s)
    (inside : ∀ᶠ i in atTop, x i ∈ I.field.core.realDomain)
    (q : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, AnalyticAt ℝ (w.current I) (x i) ∧
      ‖iteratedFDeriv ℝ q (w.current I) (x i)‖ ≤ ε := by
  obtain ⟨ok,_,_⟩ := (calculus.1 I).1 w.formula reg.admissible
  exact I.history.strict_jets_tracking w.formula ok
    (reg.strict_coefficients (Option.some_get ok).symm) tr inside q hε

end Width

#print axioms StageHistory.strict_jets_tracking
#print axioms Width.Regular.jets_tracking

end Hilbert16.CleanRoom
