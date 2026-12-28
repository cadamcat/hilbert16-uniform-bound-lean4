import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.ExactInputs
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReadFormula
import Hilbert16.CleanRoom.RegimeNear
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionPairAdvance
import Hilbert16.CleanRoom.Tools.RestrictionPrefixPath
import Hilbert16.CleanRoom.Tools.RestrictionRegimePullback
import Hilbert16.CleanRoom.Tools.RestrictionStageInduction
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
/-! # Exact retested suffix maps on the common physical room

Every admitted regime of the retested chart has the same paired
ordinary maps. The uniform ordinary and free box turns this into
an exact comparison on the common room of a selected inverse.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,818–834`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D : Endpoint source} {p : Retention E D}

/-- Pull a local comparison back to an arbitrary admitted late
regime using the actual suffix map. -/
theorem AlongFree.pulled_back_in_regime {g : Retention E D} {test : Space (D.n+D.k) → Prop}
    (ok : g.AlongFree test) {J : Endpoint source} (tail : D.Earlier J) (W : PacketRegimeWitness J.field.core) :
    ∀ᶠ a in atTop, g.FreeAdmitted (D.inputAt J tail (W.point a)) →
      ∀ᶠ y in 𝓝 (D.inputAt J tail (W.point a)), test y := by
  apply eventually_of_subseq
  intro φ hφ
  obtain ⟨u,hu,V,eq⟩ := tail.regime_pullback (reindex W φ hφ)
  refine ⟨u,?_⟩
  have tested := ok V
  rw [eq] at tested
  exact tested

/-- A comparison on all admitted regimes holds in a fixed-radius
real room, restricted by the retained free domain. -/
theorem AlongFree.uniform_radius {test : Space (D.n+D.k) → Prop} (ok : p.AlongFree test) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ x ∈ D.field.core.realDomain,
      dist x (D.anchors.point a) < r → p.FreeAdmitted x → test x := by
  have atPoint (W : PacketRegimeWitness D.field.core) :
      ∀ᶠ a in atTop, p.FreeAdmitted (W.point a) → test (W.point a) :=
    (ok W).mono fun _ h hfree => (h hfree).self_of_nhds
  obtain ⟨s,hs,eq⟩ := ordinary_free_box D.anchors (fun x => p.FreeAdmitted x → test x) atPoint 1
  let r := min (s/2) (1/2)
  refine ⟨r,lt_min (half_pos hs) (by norm_num),?_⟩
  filter_upwards [eq,D.anchors.ordinary_converges.eventually (ball_mem_nhds D.b (half_pos hs))]
    with a ready ord x inside near free
  refine ready x inside ?_ ?_ free
  · intro j
    have bound := (dist_le_pi_dist (fun j => D.anchors.point a (Fin.castAdd D.k j)) D.b j).trans_lt ord
    calc
      dist (x (Fin.castAdd D.k j)) (D.b j) ≤
          dist (x (Fin.castAdd D.k j)) (D.anchors.point a (Fin.castAdd D.k j)) +
            dist (D.anchors.point a (Fin.castAdd D.k j)) (D.b j) := dist_triangle _ _ _
      _ < r + s/2 := add_lt_add ((dist_le_pi_dist x (D.anchors.point a) _).trans_lt near) bound
      _ ≤ s := by have := min_le_left (s/2) (1/2 : ℝ); change r ≤ s/2 at this; linarith
  · intro j
    rw [← Real.dist_eq]
    exact ((dist_le_pi_dist x (D.anchors.point a) _).trans near.le).trans
      ((min_le_right (s/2) (1/2 : ℝ)).trans (by norm_num))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8500000 in
/-- Actual paired suffix maps commute along every admitted late
regime, so the comparison survives changes of the reference. -/
theorem StageReceipts.maps_along_free {skip : ℕ} (receipt : p.StageReceipts skip)
    (len : D.path.length = E.path.length + skip) (pass : p.Passive)
    (counts : ∀ a, (E.atStep a).d = (D.atStep (a+skip)).d)
    (base : ∀ q : Retention (E.atStep 0) (D.atStep (0+skip)), p.sameInsertion q → q.MatchesAlongFree) :
    ∀ a ≤ E.path.length, ∀ q : Retention (E.atStep a) (D.atStep (a+skip)), p.sameInsertion q →
      p.AlongFree (fun x => q.project ((D.atStep (a+skip)).inputAt D (D.atStep_earlier (a+skip)) x) =
        (E.atStep a).inputAt E (E.atStep_earlier a) (p.project x)) := by
  have compare := receipt.compare_at adjacentComparison counts base
  have aux : ∀ gap a : ℕ, a+gap = E.path.length →
      ∀ q : Retention (E.atStep a) (D.atStep (a+skip)), p.sameInsertion q →
        p.AlongFree (fun x => q.project ((D.atStep (a+skip)).inputAt D (D.atStep_earlier (a+skip)) x) =
          (E.atStep a).inputAt E (E.atStep_earlier a) (p.project x)) := by
    intro gap
    induction gap with
    | zero =>
      intro a ha
      rw [Nat.add_zero] at ha
      subst a
      have final {U V : Endpoint source} (eu : U = E) (ev : V = D)
          (older : U.Earlier E) (newer : V.Earlier D)
          (q : Retention U V) (keep : p.sameInsertion q) :
          p.AlongFree (fun x => q.project (V.inputAt D newer x) = U.inputAt E older (p.project x)) := by
        subst U V
        have count := counts E.path.length
        rw [← len,E.atStep_length,D.atStep_length] at count
        obtain rfl := eq_of_sameInsertion pass keep count
        simp only [Endpoint.inputAt_refl]
        exact fun _ => Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
      intro q keep
      exact final E.atStep_length ((congrArg D.atStep len.symm).trans D.atStep_length)
        (E.atStep_earlier _) (D.atStep_earlier _) q keep
    | succ gap ih =>
      intro a ha q ins
      have lt : a < E.path.length := by omega
      obtain ⟨g,u,i,j,oldStage,keep,step,old,new⟩ := receipt.adjacent lt
      have same : g.sameInsertion q :=
        ⟨ins.1.trans keep.1.symm,ins.2.1.trans keep.2.1.symm,ins.2.2.1,
          ins.2.2.2.trans keep.2.2.2.symm⟩
      obtain rfl := eq_of_sameInsertion keep.2.2.1 same (counts a)
      obtain ⟨next,keepNext⟩ := receipt.retention_at len pass (a+1) (by omega)
      have nextIns : g.sameInsertion next :=
        ⟨keepNext.1.trans keep.1.symm,keepNext.2.1.trans keep.2.1.symm,keepNext.2.2.1,
          keepNext.2.2.2.trans keep.2.2.2.symm⟩
      have tailMaps := ih (a+1) (by omega) next keepNext
      have stepMaps := (adjacentComparisonAndMaps g next keep.2.2.1 nextIns
        (counts a) (counts (a+1)) old new step
        (compare a lt.le g keep)).2
      let oldStep := E.atStep_mono (Nat.le_succ a) (by omega : a+1 ≤ E.path.length)
      let newStep := D.atStep_mono (by omega : a+skip ≤ a+1+skip)
        (by omega : a+1+skip ≤ D.path.length)
      let oldTail := E.atStep_earlier (a+1)
      let newTail := D.atStep_earlier (a+1+skip)
      intro W
      have here := (stepMaps oldStep newStep).pulled_back_in_regime newTail W
      filter_upwards [tailMaps W,p.project_admitted_free W,here] with t past oldRoom localStep keepFree
      have localTail := past keepFree
      have admitted : next.FreeAdmitted ((D.atStep (a+1+skip)).inputAt D newTail (W.point t)) := by
        unfold FreeAdmitted
        rw [localTail.self_of_nhds]
        have hit := oldTail.inside _ (oldRoom keepFree)
        exact (((E.atStep (a+1)).field.core.real_domain_product _).mp hit).2
      have cont := (newTail.analytic_input (W.point t) (W.admissible t)).continuousAt
      filter_upwards [localTail,cont.tendsto.eventually (localStep admitted)] with x ht hx
      change g.project ((D.atStep (a+skip)).inputAt D (newStep.trans newTail) x) =
        (E.atStep a).inputAt E (oldStep.trans oldTail) (p.project x)
      rw [Endpoint.inputAt_trans newStep newTail,Endpoint.inputAt_trans oldStep oldTail,
        Function.comp_apply,Function.comp_apply,hx,ht]
  intro a ha
  exact aux (E.path.length-a) a (by omega)

#print axioms AlongFree.pulled_back_in_regime
#print axioms AlongFree.uniform_radius
#print axioms StageReceipts.maps_along_free

end Hilbert16.CleanRoom.Retention
