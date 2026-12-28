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
/-! # Matched suffix maps along arbitrary admitted regimes -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : Endpoint source}

/-- Comparison along arbitrary admitted regimes passes to any actual
suffix input map, with the same relative free-room condition. -/
theorem AlongFree.on_earlier {g : Retention E D} {test : Space (D.n+D.k) → Prop}
    (h : g.AlongFree test) {J : Endpoint source} (tail : D.Earlier J)
    (W : PacketRegimeWitness J.field.core) :
    ∀ᶠ a in atTop, g.FreeAdmitted (D.inputAt J tail (W.point a)) →
      ∀ᶠ y in 𝓝 (D.inputAt J tail (W.point a)), test y := by
  apply eventually_of_subseq
  intro φ hφ
  obtain ⟨s,hs,V,eq⟩ := tail.regime_pullback (reindex W φ hφ)
  refine ⟨s,?_⟩
  have cmp := h V
  rw [eq] at cmp
  exact cmp

/-- All the earlier maps commute locally on arbitrary regimes of the
refined final chart, conditional only on admission of its retained
free inputs. Backward comparison itself pays admission at each
preceding position. -/
theorem StageReceipts.maps_along {p : Retention E D} {skip : ℕ}
    (receipt : p.StageReceipts skip)
    (len : D.path.length = E.path.length + skip) (pass : p.Passive)
    (counts : ∀ a, (E.atStep a).d = (D.atStep (a+skip)).d)
    (base : ∀ q : Retention (E.atStep 0) (D.atStep (0+skip)),
      p.sameInsertion q → q.MatchesAlongFree) :
    ∀ a ≤ E.path.length, ∀ q : Retention (E.atStep a) (D.atStep (a+skip)),
      p.sameInsertion q → p.AlongFree (fun x =>
        q.project ((D.atStep (a+skip)).inputAt D (D.atStep_earlier (a+skip)) x) =
          (E.atStep a).inputAt E (E.atStep_earlier a) (p.project x)) := by
  have compare := receipt.compare_at adjacentComparison counts base
  have inductionResult : ∀ gap a : ℕ, a+gap = E.path.length →
      ∀ q : Retention (E.atStep a) (D.atStep (a+skip)), p.sameInsertion q →
        p.AlongFree (fun x =>
          q.project ((D.atStep (a+skip)).inputAt D (D.atStep_earlier (a+skip)) x) =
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
        subst U
        subst V
        have count := counts E.path.length
        rw [← len,E.atStep_length,D.atStep_length] at count
        have eq := eq_of_sameInsertion pass keep count
        subst q
        simp only [Endpoint.inputAt_refl]
        intro W
        exact Eventually.of_forall fun _ _ => Eventually.of_forall fun _ => rfl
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
        ⟨keepNext.1.trans keep.1.symm,keepNext.2.1.trans keep.2.1.symm,
          keepNext.2.2.1,keepNext.2.2.2.trans keep.2.2.2.symm⟩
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
      filter_upwards [tailMaps W,p.project_admitted_free W,(stepMaps oldStep newStep).on_earlier newTail W] with t tail admitted here free
      have inside := oldTail.inside _ (admitted free)
      have eq := (tail free).self_of_nhds
      have freeNext : next.FreeAdmitted ((D.atStep (a+1+skip)).inputAt D newTail (W.point t)) := by
        unfold FreeAdmitted
        rw [eq]
        exact (((E.atStep (a+1)).field.core.real_domain_product _).mp inside).2
      have cont := (newTail.analytic_input (W.point t) (W.admissible t)).continuousAt
      filter_upwards [tail free,cont.tendsto.eventually (here freeNext)] with x ht hs
      rw [Endpoint.inputAt_trans newStep newTail,Endpoint.inputAt_trans oldStep oldTail,
        Function.comp_apply,Function.comp_apply,hs,ht]
  intro a ha
  exact inductionResult (E.path.length-a) a (by omega)

/-- Read the same conclusion at the actual paired ancestors. -/
theorem StageReceipts.maps_along_endpoints {p : Retention E D} {skip : ℕ}
    (receipt : p.StageReceipts skip)
    (len : D.path.length = E.path.length + skip) (pass : p.Passive)
    (counts : ∀ a, (E.atStep a).d = (D.atStep (a+skip)).d)
    (base : ∀ q : Retention (E.atStep 0) (D.atStep (0+skip)), p.sameInsertion q → q.MatchesAlongFree)
    {a : ℕ} (ha : a ≤ E.path.length) {U V : Endpoint source}
    (old : U = E.atStep a) (new : V = D.atStep (a+skip))
    (oldTail : U.Earlier E) (newTail : V.Earlier D)
    (q : Retention U V) (ins : p.sameInsertion q) :
    p.AlongFree (fun x => q.project (V.inputAt D newTail x) = U.inputAt E oldTail (p.project x)) := by
  subst U
  subst V
  exact receipt.maps_along len pass counts base a ha q ins

#print axioms AlongFree.on_earlier
#print axioms StageReceipts.maps_along
#print axioms StageReceipts.maps_along_endpoints

end Hilbert16.CleanRoom.Retention
