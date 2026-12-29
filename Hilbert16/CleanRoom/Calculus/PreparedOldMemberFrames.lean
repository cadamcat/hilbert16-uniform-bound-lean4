import Hilbert16.CleanRoom.Calculus.OldMemberFrameSettings
import Hilbert16.CleanRoom.Calculus.SelectedColumnAnswer
/-! # The common frame lead at the selected sweep order -/

noncomputable section

namespace Hilbert16.CleanRoom.Series

open Set Hilbert16.CleanRoom.JointGrowth.ReserveDraft Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k q v : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {V : ServedChart S.context} {Ko : PacketCore Tag F (n + q) (Fin.append b u)}
  {frameCut : PacketRestriction S.context Ko} {old : Fin v → FrameAtom Ko}
  {g : Fin v → PacketRequest m (n + q) k (Fin.append b u) → ℝ}
  (law : PreparedListAnswerData (V.restrict frameCut) old g)

/-- Common room and lead for the two earlier trial services. -/
def PreparedOldMemberFrameService {depth : RayDepth V.chart} {order : ℕ}
    (template : PacketRequest m (n + q) k (Fin.append b u)) (cleanupOrder : ℕ)
    (cap : Fin m → ℝ) (near : Set (ComplexSpace (n + q))) (jets : ℕ) (lead : ℝ) : Prop :=
  IsOpen near ∧ Blueprint.complexify (Fin.append b u) ∈ near ∧ 0 ≤ lead ∧
      ∀ a : law.Answer, template.SameBeforeCeiling ((law.working a).controls.withItems template) →
        (∀ j, (law.working a).controls.maximumJoinEpsilon j ≤ cap j) →
        ∀ (reserve oldReserve sideFloor : ℝ) (reserve0 : 0 ≤ reserve) (old0 : 0 ≤ oldReserve)
          (paid : law.reserve a ≤ oldReserve),
          ∃ (sidePrimary sideColumns : ℝ),
            WindowServesRoomsAt V.chart V.mark order V.power near depth jets
              ((((law.working a).controls.forSweepOrder cleanupOrder).raiseSideWeight sideFloor).withBackstep
                ((law.working a).controls.backstep + reserve) (le_add_of_nonneg_right reserve0)) sidePrimary lead ∧
            ∀ {R : PacketRequest m n k b} {span step incoming : ℝ},
              R.backstep + span ≤ (law.working a).controls.backstep → span + oldReserve + step + 3 ≤ incoming →
              Nonempty (AdmittedSweepOrderedColumnService law a R near order jets sideColumns lead span step incoming)

/-- Choose the two earlier trials at the orders paid by the selected answer. -/
theorem preparedOldMemberFrameSettings_at_orders
    {depth : RayDepth V.chart} {order : ℕ}
    (template : PacketRequest m (n + q) k (Fin.append b u)) (cleanupOrder : ℕ)
    (short : law.ShortWindows)
    (keyP keyE : PacketRequest m (n + q) k (Fin.append b u))
    {nearP nearE : Set (ComplexSpace (n + q))} {jetsP jetsE : ℕ} {leadP leadE : ℝ}
    (fitP : (template.forSweepOrder cleanupOrder).SameBeforeCeiling keyP)
    (fitE : (template.forSweepOrder 0).SameBeforeCeiling keyE)
    (openP : IsOpen nearP) (openE : IsOpen nearE)
    (germP : Blueprint.complexify (Fin.append b u) ∈ nearP)
    (germE : Blueprint.complexify (Fin.append b u) ∈ nearE)
    (leadP0 : 0 ≤ leadP)
    (serveP : ∀ R, keyP.SameBeforeCeiling R →
      (∀ j, R.maximumJoinEpsilon j ≤ keyP.maximumJoinEpsilon j) →
      ∃ side, WindowServesRoomsAt V.chart V.mark order V.power nearP depth jetsP R side leadP)
    (serveE : ∀ R, keyE.SameBeforeCeiling R →
      (∀ j, R.maximumJoinEpsilon j ≤ keyE.maximumJoinEpsilon j) →
      ∃ side, WindowServesRoomsAt V.chart V.mark order V.power nearE depth jetsE R side leadE) :
    PreparedOldMemberFrameService law (depth := depth) (order := order) template cleanupOrder
        (fun j => min (keyP.maximumJoinEpsilon j) (keyE.maximumJoinEpsilon j))
        (nearP ∩ nearE) (max jetsP jetsE) (max leadP leadE) := by
  let lead := max leadP leadE
  let jets := max jetsP jetsE
  refine ⟨openP.inter openE, ⟨germP, germE⟩,
    leadP0.trans (le_max_left _ _), ?_⟩
  intro a same angles reserve oldReserve sideFloor reserve0 old0 enoughOld
  let W := (law.working a).controls
  let Primary := ((W.forSweepOrder cleanupOrder).raiseSideWeight sideFloor).withBackstep
    (W.backstep + reserve) (le_add_of_nonneg_right reserve0)
  have equalSweep : W.forSweepOrder (law.good a).sweeps.order = W.forSweepOrder 0 := by
    obtain ⟨jet, taylor⟩ := short.orders a
    change (law.good a).sweeps.order ≤ W.jetOrder at jet
    change (law.good a).sweeps.order ≤ W.taylorOrder at taylor
    simp only [PacketRequest.forSweepOrder, max_eq_right (jet.trans (le_max_left _ _)),
      max_eq_right taylor, zero_max]
  let Earlier := replyReferenceRequest (W.forSweepOrder (law.good a).sweeps.order) oldReserve old0
  have sameP : keyP.SameBeforeCeiling (Primary.withItems template) :=
    fitP.symm.trans ((same.forSweepOrder cleanupOrder).trans
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
  have sameE : keyE.SameBeforeCeiling (Earlier.withItems template) :=
    fitE.symm.trans ((same.forSweepOrder 0).trans (by
      dsimp only [Earlier]
      rw [equalSweep]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))
  obtain ⟨sideP, serveP⟩ := serveP (Primary.withItems template) sameP (fun j => (angles j).trans (min_le_left _ _))
  obtain ⟨sideE, serveE⟩ := serveE (Earlier.withItems template) sameE (fun j => (angles j).trans (min_le_right _ _))
  have readP : WindowServesRoomsAt V.chart V.mark order V.power nearP depth jetsP Primary sideP leadP :=
    WindowServesRoomsAt.removeItems (W := Primary) (I := template) serveP
  have readE : WindowServesRoomsAt V.chart V.mark order V.power nearE depth jetsE Earlier sideE leadE :=
    WindowServesRoomsAt.removeItems (W := Earlier) (I := template) serveE
  refine ⟨sideP, sideE,
    WindowServesRoomsAt.raiseJets (WindowServesRoomsAt.raiseLead readP (le_max_left _ _) inter_subset_left) (le_max_left _ _),
    ?_⟩
  intro R span step incoming anchored enough
  exact ⟨⟨oldReserve, enoughOld, old0, depth,
    WindowServesRoomsAt.raiseJets
      (WindowServesRoomsAt.raiseLead readE (le_max_right _ _) inter_subset_right) (le_max_right _ _),
    anchored, enough⟩⟩

end Hilbert16.CleanRoom.Series
