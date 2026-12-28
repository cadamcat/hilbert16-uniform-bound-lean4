import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.Calculus.RetestStoredRight
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.AdmittedStart
import Hilbert16.CleanRoom.Tools.ClosedFrontSteps
import Hilbert16.CleanRoom.Tools.ClosedMoves
import Hilbert16.CleanRoom.Tools.ClosedStartCore
import Hilbert16.CleanRoom.Tools.RestrictStepShape
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.UniversalCoarse
import Hilbert16.CleanRoom.Tools.ZeroSectionAdmitted
import Hilbert16.CleanRoom.Transport
/-! # The zero section of an admitted chart at an actual zero section

A passive comparison from a chart with the origin as base point ends at a
chart with the origin as base point. So a realization chart of a chart
which is cut by an actual zero section, after storing the unit of a width
and one selection, is cut by a zero section which realizes the cut chart.
Source: `05-elimination.tex:35–58,870–909,931–941`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- A passive comparison from a chart with the origin as base point ends
at a chart with the origin as base point. -/
theorem base_zero_of_passive {E D : Endpoint source} (p : Retention E D) (pass : p.Passive)
    (zero : E.b = 0) : D.b = 0 := by
  funext j
  by_cases h : j ∈ range p.ordinary
  · obtain ⟨a,rfl⟩ := h
    rw [p.base,zero]
    rfl
  · exact pass.2 j h

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A realization chart of a chart which is cut by an actual zero section
is, after storing the unit of a regular moderate width and one selection,
cut by a zero section which realizes the cut chart, with the width read at
the section and its comparison and room. -/
theorem zero_section_admitted_at [flag : Retention.StoreFlag] (calculus : Packages.FormulaPacketClosure source)
    {W' I K : Endpoint source} {l : ℕ} (step : ActualStep W' I (.restrict l))
    (p : Retention W' K) (posK : 0 < K.n) {sub track : ℕ → ℕ} {J : Endpoint source}
    (adm : p.Admitted sub) (keep : p.KeepsAddedAt J track)
    (w : StageWidth K) (regular : w.Regular K) (paid : w.moderateUnit K)
    {σ : ℕ → ℝ} (comparable : ComparableLogs (w.current K ∘ K.anchors.point) σ)
    {pw : ℕ} (hpw : 1 ≤ pw) {k₀ : ℕ} (free : Fin k₀ → Fin K.k)
    (room : RoomIn K.anchors.point (w.current K ∘ K.anchors.point) pw
      (frozenSlice free K.anchors.point) K.field.core.realDomain)
    (small : ∀ᶠ a in atTop, ∀ i : Fin K.n, i.val + 1 = K.n →
      |K.anchors.point a (Fin.castAdd K.k i)| ≤ w.current K (K.anchors.point a) ^ (pw+1)) :
    ∃ (K' U : Endpoint source) (Q : Segment K K K') (sec : SectionOf K' U) (v : StageWidth K')
      (u : StageWidth U) (q : Retention I U),
      Q.Plain ∧ Q.Hits ∧ Q.changes = [.store w.unit,.select] ∧ K.n = K'.n ∧
      q.Admitted (sub ∘ Q.index) ∧ q.sameInsertion p ∧
      (∀ (j : Fin (I.d+1)) (j' : Fin (W'.d+1)), j.val = j'.val → (q.slot j).val = (p.slot j').val) ∧
      q.KeepsAddedAt J (track ∘ Q.index) ∧ u.Regular U ∧ u.moderateUnit U ∧
      HEq u.exponent w.exponent ∧
      v.Regular K' ∧ v.moderateUnit K' ∧ HEq v.exponent w.exponent ∧
      EqOn (v.current K') (w.current K ∘ Q.atStart) K'.field.core.realDomain ∧
      EqOn (u.current U) (v.current K' ∘ K'.inputAt U sec.2.2.2.1) U.field.core.realDomain ∧
      ComparableLogs (u.current U ∘ U.anchors.point) (σ ∘ Q.index) ∧
      EqOn (u.current U) (w.current K ∘ K.inputAt U (Q.earlier.trans sec.2.2.2.1))
        U.field.core.realDomain ∧
      ((p.ClosedThrough sub false → ¬ (∀ i ∈ W'.instructions, i.Front ∨ i = .adjust) →
        q.ClosedThrough (sub ∘ Q.index) false) ∧
       (p.ClosedThroughFront sub false → ¬ (∀ i ∈ W'.instructions, i.Front ∨ i = .adjust) →
        q.ClosedThroughFront (sub ∘ Q.index) false)) ∧
      (∃ (adm₀ : Stage.wellFormed K.slots K.anchors w.unit) (ok : (K.history.packet w.unit).isSome)
        (pos : ((K.history.packet w.unit).get ok).Positive) (can : Stage.canStore K.slots K.anchors w.unit ok)
        (t : ℕ → ℕ) (ht : StrictMono t),
        K' = (rightStored w.unit adm₀ ok pos can).selectAnchors t ht ∧ Q.index = storeClock w.unit ok can ∘ t ∧
        HEq Q.atStart (@id (Space (K.n + K.k)))) ∧
      ∃ free' : Fin k₀ → Fin U.k, (∀ j, (free' j).val = (free j).val) ∧
        RoomIn U.anchors.point (u.current U ∘ U.anchors.point) pw
          (frozenSlice free' U.anchors.point) U.field.core.realDomain := by
  obtain ⟨TE,ME,KE,dE,FE,YE,BE,HE,okE,SE,hE,hI⟩ := step.section_shape rfl
  subst hE hI
  have zeroK : K.b = 0 := p.base_zero_of_passive adm.toReplays.chronological.2.1 rfl
  rcases K with ⟨Tag,M,Kk,N,d,G,c,Y,B,H⟩
  change 0 < N at posK
  obtain ⟨l',rfl⟩ : ∃ l', N = l'+1 := ⟨N-1,by omega⟩
  change c = 0 at zeroK
  subst zeroK
  obtain ⟨K',U,Q,sec,v,u,q,plain,hits,changes,dimK,qadm,ins,names,rest⟩ :=
    free_thickness_zero_admitted calculus HE H p okE SE adm keep w regular paid comparable hpw free room small
  refine ⟨K',U,Q,sec,v,u,q,plain,hits,changes,dimK,qadm,ins,fun j j' hj => ?_,rest⟩
  rw [names j]
  exact congrArg (fun x => (p.slot x).val) (Fin.ext hj)

#print axioms base_zero_of_passive
#print axioms zero_section_admitted_at

end Hilbert16.CleanRoom.Retention
