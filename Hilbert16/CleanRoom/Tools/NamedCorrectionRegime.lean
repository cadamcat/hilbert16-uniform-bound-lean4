import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestCorrectionLift
import Hilbert16.CleanRoom.Calculus.RetestFreeCorrectionCase
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorClock
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedCoordinates
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.ActivePrimitiveReference
import Hilbert16.CleanRoom.Tools.RetestCorrectionFreeRoom
import Hilbert16.CleanRoom.Tools.RetestReplayAdjust
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.RoomHistory
import Hilbert16.EliminationCharts.PacketPerturbationRegimes
/-! # Admission of the corrected free references

Source: `05-elimination.tex:138–155,383–401,943–968`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : Endpoint source} {p : Retention E D}

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The selected primitive correction and the earlier cut admission
supply an actual regime for the next correction in the refined chart. -/
theorem exists_named_correction_regime
    (offset : ℕ → Space (E.n+E.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0)
    (ok : RegimeAt (E.slots 0).core (fun a => E.anchors.point a + offset a))
    {u v w : ℕ → ℕ} (same : p.SameStage (v ∘ w))
    (hit : ∀ a, p.project (D.anchors.point a) = E.anchors.point (v (w a)))
    (first : D.first = J) (keep : p.KeepsAddedAt J (u ∘ w))
    (cuts : D.history.chain.cutsAdmit (fun x : Space D.k => x ∘ p.free ∈ E.field.core.freeDomain)) :
    let E' := E.adjustCoordinates offset small fixed ok
    ∀ (g : Retention E'.first J), p.sameInsertion g → FloorPlan.correctedAt (V := E') g v u →
      ∃ (t : ℕ → ℕ), StrictMono t ∧ RegimeAt D.field.core (fun a =>
        D.anchors.point (t a) + p.liftCorrection (offset (v (w (t a))))) := by
  intro E' g ins corrected
  let sub := v ∘ w
  let x (a : ℕ) := D.anchors.point a + p.liftCorrection (offset (sub a))
  have exactHit (a : ℕ) : p.project (x a) = E'.anchors.point (sub a) := by
    rw [show E'.anchors.point = ok.choose.point from rfl,ok.choose_spec]
    change p.project (D.anchors.point a + p.liftCorrection (offset (sub a))) = _
    rw [p.project_add,hit a,p.project_liftCorrection]
    rfl
  have oldAdmit (a : ℕ) : p.FreeAdmitted (x a) := by
    unfold Retention.FreeAdmitted
    rw [exactHit a]
    exact ((E'.field.core.real_domain_product _).mp (E'.anchors.admissible _)).2
  have last : E'.path.getLast?.map Position.instruction = some .adjust := by
    change (Position.append E E.path .adjust id id).getLast?.map Position.instruction = _
    simp [Position.append]
  let older := E'.first_earlier_active
  obtain ⟨y,read,added,regime,_⟩ := corrected E' older (Or.inl rfl) last
  have hk : J.k = D.k := by rw [← first]; exact D.first_k
  have oldK : E'.first.k = E.k := E'.first_k
  have fr (a : ℕ) : (fun i : Fin J.k => D.field.freeInput (x a) (Fin.cast hk i)) = J.field.freeInput (y (w a)) := by
    apply p.freeVector_eq_of_correction g oldK hk ins
    · intro i j eq
      have projected := read (w a)
      rw [E'.indexAt_refl] at projected
      change g.project (y (w a)) = E'.first.inputAt E' older (E'.anchors.point (v (w a))) at projected
      rw [exactHit a,projected]
      have free := older.read_free E'.first_k (E'.anchors.point (v (w a))) i
      change E'.first.inputAt E' older (E'.anchors.point (v (w a))) (Fin.natAdd E'.first.n i) =
        E'.anchors.point (v (w a)) (Fin.natAdd E.n j)
      rw [free,show Fin.cast E'.first_k i = j from Fin.ext eq]
      rfl
    · intro i j eq fresh
      have fresh' : j ∉ range g.free := by
        rintro ⟨l,rfl⟩
        let l' : Fin E.k := Fin.cast oldK l
        have transported {a a' c c' : ℕ} (aEq : a=a') (cEq : c=c')
            {f : Fin a ↪o Fin c} {g : Fin a' ↪o Fin c'} (same : HEq f g)
            (i : Fin a) (j : Fin a') (e : i.val=j.val) : (f i).val = (g j).val := by
          subst a'
          subst c'
          obtain rfl := eq_of_heq same
          rw [Fin.ext e]
        exact fresh ⟨l',Fin.ext ((transported oldK hk ins.2.1 l l' rfl).symm.trans eq.symm)⟩
      have same := added (w a) (Fin.natAdd J.n j) (g.free_position_outside fresh')
      have zero := p.liftCorrection_addedFree (offset (sub a)) fresh
      change D.anchors.point a (Fin.natAdd D.n i) + p.liftCorrection (offset (sub a)) (Fin.natAdd D.n i) = _
      rw [zero,add_zero]
      exact ((keep a).2.2 i j eq fresh).trans same.symm
  have initial (a : ℕ) : (fun i : Fin J.k => D.field.freeInput (x a) (Fin.cast hk i)) ∈ J.field.core.freeDomain := by
    rw [fr a]
    obtain ⟨W,eq⟩ := regime
    rw [← congrFun eq (w a)]
    exact ((J.field.core.real_domain_product _).mp (W.admissible _)).2
  have close : Tendsto (fun a => x a - D.anchors.point a) atTop (𝓝 0) := by
    have eq (a : ℕ) : x a - D.anchors.point a = p.liftCorrection (offset (sub a)) := by
      change D.anchors.point a + p.liftCorrection (offset (sub a)) - D.anchors.point a = _
      exact add_sub_cancel_left _ _
    simp only [eq]
    exact p.liftCorrection_tendsto (s := offset ∘ sub) (small.comp same.1.tendsto_atTop)
  have mem := p.corrected_room_of_initial_free first cuts x initial oldAdmit close
  obtain ⟨N₀,late⟩ := eventually_atTop.mp mem
  let f (a : ℕ) := a + N₀
  have hf : StrictMono f := fun _ _ hab => Nat.add_lt_add_right hab _
  obtain ⟨t,ht,W,points⟩ := Hilbert16.EliminationCharts.packet_perturbation_regime
    (reindex D.anchors f hf) (x ∘ f) (fun a => late (a + N₀) (Nat.le_add_left _ _))
    (close.comp hf.tendsto_atTop)
  let t' := f ∘ t
  have ht' : StrictMono t' := hf.comp ht
  have reg : RegimeAt D.field.core (fun a => D.anchors.point (t' a) + p.liftCorrection (offset (sub (t' a)))) :=
    ⟨W,funext points⟩
  exact ⟨t',ht',reg⟩

#print axioms exists_named_correction_regime

end Hilbert16.CleanRoom.Retention
