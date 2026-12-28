import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.AtPrefix
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedAdjustment
import Hilbert16.CleanRoom.Calculus.RetestPairedNarrowing
import Hilbert16.CleanRoom.Calculus.RetestPairedSelection
import Hilbert16.CleanRoom.CenterRoom
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Closure
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InstructionPrefix
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.Operand
import Hilbert16.CleanRoom.RawGraph
import Hilbert16.CleanRoom.RegimeTransfer
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.SegmentStages
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.Tools.AddedRows
import Hilbert16.CleanRoom.Tools.RestrictionActualStep
import Hilbert16.CleanRoom.Tools.RestrictionFreeSolve
import Hilbert16.CleanRoom.Tools.RestrictionSuffixMaps
import Hilbert16.CleanRoom.Transport
/-! # Pulling arbitrary regimes back through the computed history -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {U V E : Endpoint source}

private theorem pullback_step {Tag Tag' : Type} {M K N L : ℕ} {G : FlagSignature M K}
    {b : Space N} {c : Space L}
    {C : PacketCore Tag G N b} {D : PacketCore Tag' G L c}
    (W : PacketRegimeWitness D) (f : Space (L+K) → Space (N+K))
    (inside : ∀ x ∈ D.realDomain, f x ∈ C.realDomain)
    (ord : Tendsto (fun a j => f (W.point a) (Fin.castAdd K j)) atTop (𝓝 b))
    (free : ∀ x j, f x (Fin.natAdd N j) = x (Fin.natAdd L j)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt C (f ∘ W.point ∘ s) := by
  obtain ⟨s,hs,reg⟩ := regimeAt_of_free W C (f ∘ W.point)
    (fun a => inside _ (W.admissible a)) ord (fun a j => free _ j)
  exact ⟨s,hs,reg⟩

private theorem inputAt_append {U V : Endpoint source} {i : Instruction}
    {f : Space (V.n+V.k) → Space (U.n+U.k)} {s : ℕ → ℕ}
    (h : U.Earlier V) (path : V.path = Position.append U U.path i f s) :
    U.inputAt V h = f := (Endpoint.at_last_step path).choose_spec.1

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The pullback of a regime through one actual instruction contains
an old regime on a further subsequence. -/
theorem ActualStep.regime_pullback {i : Instruction} (step : ActualStep U V i) (h : U.Earlier V)
    (W : PacketRegimeWitness V.field.core) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt U.field.core (U.inputAt V h ∘ W.point ∘ s) := by
  cases step
  case absorb f adm ok pos can =>
    have eq := inputAt_append (U := U) (V := (U.history.absorb f adm ok pos can).endpoint) h (i := .absorb f) (f := id)
      (s := fun a => a + (Stage.store_tail U.slots U.anchors f ok U.history.ready can).choose) rfl
    rw [eq]
    exact pullback_step W id (fun x hx =>
      (Stage.store_restriction U.slots U.anchors f ok U.history.ready can).real_subset hx)
      W.ordinary_converges (fun _ _ => rfl)
  case move l c M ok points =>
    have eq := inputAt_append h (i := M.instruction) (f := M.input U.k) (s := id) rfl
    rw [eq]
    exact pullback_step W (M.input U.k) (fun _ hx => (M.actual U.slots ok 0 hx).1)
      ((move_continuous M).comp (tendsto_comap_iff.mpr W.ordinary_converges)) (move_free M)
  case solve Tag M K l q d G c u Y B H idx reg ok s strict along =>
    let J := (Stage.solveWithRaws Y B idx H.ready reg).get ok
    have eq := inputAt_append h (i := .solve c u idx) (f := J.input) (s := s) rfl
    rw [eq]
    exact pullback_step W J.input (fun _ hx => (J.actual 0 hx).1)
      (H.solved_ordinary_regime idx reg ok W) (fun x j => by
        change J.input x (Fin.natAdd (l+q) j) = x (Fin.natAdd l j)
        simp [J,Stage.Solution.input,realOrdinaryGraphInput,packetFreeInput])
  case adjust offset small fixed ok =>
    have eq := inputAt_append (U := U) (V := U.adjustCoordinates offset small fixed ok) h (i := .adjust) (f := id) (s := id) rfl
    rw [eq]
    exact ⟨id,strictMono_id,W,rfl⟩
  case narrow O F cut points =>
    have eq := inputAt_append (U := U) (V := U.narrowTo O F cut points) h (i := .narrow O F) (f := id) (s := id) rfl
    rw [eq]
    exact pullback_step W id (fun _ hx => (cut.choose 0).2.2.2 hx) W.ordinary_converges (fun _ _ => rfl)
  case select s strict =>
    have eq := inputAt_append (U := U) (V := U.selectAnchors s strict) h (i := .select) (f := id) (s := s) rfl
    rw [eq]
    exact ⟨id,strictMono_id,W,rfl⟩

/-- Pullbacks through arbitrary finite suffixes preserve regimes
after selection of a further subsequence. -/
theorem Endpoint.regime_pullback_at (E : Endpoint source) (W : PacketRegimeWitness E.field.core) :
    ∀ a ≤ E.path.length, ∃ s : ℕ → ℕ, StrictMono s ∧
      RegimeAt (E.atStep a).field.core ((E.atStep a).inputAt E (E.atStep_earlier a) ∘ W.point ∘ s) := by
  have aux : ∀ gap a : ℕ, a+gap = E.path.length → ∃ s : ℕ → ℕ, StrictMono s ∧
      RegimeAt (E.atStep a).field.core ((E.atStep a).inputAt E (E.atStep_earlier a) ∘ W.point ∘ s) := by
    intro gap
    induction gap with
    | zero =>
      intro a ha
      rw [Nat.add_zero] at ha
      subst a
      have final {D : Endpoint source} (eq : D = E) (h : D.Earlier E) :
          ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt D.field.core (D.inputAt E h ∘ W.point ∘ s) := by
        subst D
        rw [Endpoint.inputAt_refl]
        exact ⟨id,strictMono_id,W,rfl⟩
      exact final E.atStep_length (E.atStep_earlier _)
    | succ gap ih =>
      intro a ha
      have ha' : a < E.instructions.length := by simpa [Endpoint.instructions] using (show a < E.path.length by omega)
      obtain ⟨s,hs,U,eq⟩ := ih (a+1) (by omega)
      obtain ⟨i,read⟩ : ∃ i, E.instructions[a]? = some i :=
        ⟨_,List.getElem?_eq_getElem ha'⟩
      let step := E.atStep_mono (Nat.le_succ a) (by omega : a+1 ≤ E.path.length)
      obtain ⟨t,ht,reg⟩ := (E.each_actual a i read).regime_pullback step U
      rw [eq] at reg
      refine ⟨s ∘ t,hs.comp ht,?_⟩
      rw [Endpoint.inputAt_trans step (E.atStep_earlier (a+1))]
      exact reg
  intro a ha
  exact aux (E.path.length-a) a (by omega)

theorem Endpoint.Earlier.regime_pullback (h : U.Earlier V) (W : PacketRegimeWitness V.field.core) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ RegimeAt U.field.core (U.inputAt V h ∘ W.point ∘ s) := by
  have le : U.path.length ≤ V.path.length := by
    have eq := congrArg List.length h.instructions_eq
    simp [Endpoint.instructions,List.length_take] at eq
    omega
  have eq := h.atStep_length
  obtain ⟨s,hs,reg⟩ := V.regime_pullback_at W U.path.length le
  have transport {D D' : Endpoint source} (eq : D = D') (older : D.Earlier V) (newer : D'.Earlier V)
      (r : RegimeAt D.field.core (D.inputAt V older ∘ W.point ∘ s)) :
      RegimeAt D'.field.core (D'.inputAt V newer ∘ W.point ∘ s) := by
    subst D'
    exact r
  exact ⟨s,hs,transport eq (V.atStep_earlier _) h reg⟩

#print axioms ActualStep.regime_pullback
#print axioms Endpoint.regime_pullback_at
#print axioms Endpoint.Earlier.regime_pullback

end Hilbert16.CleanRoom
