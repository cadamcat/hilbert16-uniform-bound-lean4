import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RetestMoveArrays
import Hilbert16.CleanRoom.Calculus.RetestPairedMoves
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FormulaSyntax
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Leading
import Hilbert16.CleanRoom.Move
import Hilbert16.CleanRoom.RawPositiveMove
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.RetainedAffine
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.StepSegments
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.Tools.PromotionSectionChronology
import Hilbert16.CleanRoom.Tools.PromotionSectionPrefix
import Hilbert16.CleanRoom.Tools.RestrictionMovePair
import Hilbert16.CleanRoom.Transport
/-! # Matched physical parents and their projected charts

The passive block stays first when the matched last ordinary
coordinate is projected away in both charts. The lower comparisons
carry the same inserted nodes, free inputs and tested primitive.
Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:233–269,838–845`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Retention
open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {TE TD : Type} {ME MD KE KD l l' dE dD : ℕ}
  {FE : FlagSignature ME KE} {FD : FlagSignature MD KD}
  {YE : Fin (dE+1) → RealPacketField TE FE (l+1) 0}
  {YD : Fin (dD+1) → RealPacketField TD FD (l'+1) 0}
  {BE : PacketRegimeWitness (YE 0).core} {BD : PacketRegimeWitness (YD 0).core}
  (HE : StageHistory source YE BE) (HD : StageHistory source YD BD)
  (p : Retention HE.endpoint HD.endpoint)
  (okE : ((Move.section l).calculate YE).isSome) (okD : ((Move.section l').calculate YD).isSome)
  (SE : RegimeAt ((Move.section l).slots YE okE 0).core ((Move.section l).sample KE BE.point))
  (SD : RegimeAt ((Move.section l').slots YD okD 0).core ((Move.section l').sample KD BD.point))

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The immediate zero sections of a matched physical pair retain
the entire chronological comparison at the same clock, including
when both parent anchors have nonzero transverse coordinates. -/
theorem section_comparison {s : ℕ → ℕ} (chron : p.chronological s)
    (primitive : ∃ (g : Retention HE.endpoint.first HD.endpoint.first) (u : ℕ → ℕ), g.Primitive u ∧ p.sameInsertion g) :
    ∃ (q : Retention (HE.move (Move.section l) okE SE).endpoint (HD.move (Move.section l') okD SD).endpoint),
      q.Starts s ∧ q.chronological s ∧ p.sameInsertion q ∧
      (∀ i : Fin l, p.ordinary i.castSucc = (q.ordinary i).castSucc) ∧
      p.ordinary (Fin.last l) = Fin.last l' := by
  let E := HE.endpoint
  let D := HD.endpoint
  let M := Move.section l
  let N := Move.section l'
  have dim : l+1 ≤ l'+1 := by
    have h : HE.endpoint.n ≤ HD.endpoint.n := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding p.ordinary
    exact h
  let ord : Fin l ↪ Fin l' := ⟨fun i => ⟨l'-l+i.val,by have := i.isLt; omega⟩,fun i j h => by
    apply Fin.ext
    have eq := congrArg Fin.val h
    change l'-l+i.val = l'-l+j.val at eq
    omega⟩
  let q := p.moved M N okE okD SE SD ord (fun _ => rfl)
  have pord (i : Fin l) : p.ordinary i.castSucc = (ord i).castSucc := by
    apply Fin.ext
    have eq := chron.2.1.1 i.castSucc
    change (p.ordinary i.castSucc).val = (l'+1)-(l+1)+i.val at eq
    change (p.ordinary i.castSucc).val = l'-l+i.val
    omega
  have plast : p.ordinary (Fin.last l) = Fin.last l' := by
    apply Fin.ext
    have eq := chron.2.1.1 (Fin.last l)
    change (p.ordinary (Fin.last l)).val = l'+1-(l+1)+l at eq
    change (p.ordinary (Fin.last l)).val = l'
    omega
  have pass : q.Passive := ⟨fun _ => rfl,fun _ _ => rfl⟩
  have kept : p.sameInsertion q := ⟨HEq.rfl,HEq.rfl,pass,by change l'-l = l'+1-(l+1); omega⟩
  have step : p.step M.instruction N.instruction := by
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨l,l',rfl,rfl,rfl,rfl,?_⟩)))
    exact congrArg Fin.val plast
  have maps := p.moved_map M N okE okD SE SD ord (fun _ => rfl) chron.2.1 pass step
  have ordinary : ∀ x, coordinateSelector (𝕜 := ℝ) p.ordinary (N.ordinary x) = M.ordinary (coordinateSelector (𝕜 := ℝ) ord x) := by
    intro x
    funext j
    induction j using Fin.lastCases with
    | last => simp only [coordinateSelector_apply,M,N,Move.ordinary,plast,Fin.snoc_last]
    | cast j => simp only [coordinateSelector_apply,M,N,Move.ordinary,pord,Fin.snoc_castSucc]
  have continuous : Tendsto N.ordinary (𝓝 (0 : Space l')) (𝓝 (0 : Space (l'+1))) := by
    rw [tendsto_pi_nhds]
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [N,Move.ordinary,Fin.snoc_last,Pi.zero_apply] using (tendsto_const_nhds : Tendsto (fun _ : Space l' => (0:ℝ)) (𝓝 0) (𝓝 0))
    | cast i => simpa only [N,Move.ordinary,Fin.snoc_castSucc,Pi.zero_apply] using (continuous_apply i).continuousAt.tendsto (x := (0 : Space l'))
  have hit : ∀ᶠ a in atTop, q.project (SD.choose.point a) = SE.choose.point (s a) := by
    filter_upwards [chron.1.2.1] with a ha
    rw [SD.choose_spec,SE.choose_spec]
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have h := congrFun ha (Fin.castAdd HE.endpoint.k (j.castSucc : Fin HE.endpoint.n))
      simp only [Retention.project,Fin.append_left] at h
      change BD.point a (Fin.castAdd KD (p.ordinary j.castSucc)) = BE.point (s a) (Fin.castAdd KE j.castSucc) at h
      rw [pord] at h
      simp only [q,Retention.project,Fin.append_left,Retention.moved,Move.sample,Move.remove]
      change Fin.append (fun j => BD.point a (Fin.castAdd KD j.castSucc)) (fun j => BD.point a (Fin.natAdd (l'+1) j)) (Fin.castAdd KD (ord j)) =
        Fin.append (fun j => BE.point (s a) (Fin.castAdd KE j.castSucc)) (fun j => BE.point (s a) (Fin.natAdd (l+1) j)) (Fin.castAdd KE j)
      simpa only [Fin.append_left] using h
    · have h := congrFun ha (Fin.natAdd HE.endpoint.n (j : Fin HE.endpoint.k))
      simp only [Retention.project,Fin.append_right] at h
      change BD.point a (Fin.natAdd (l'+1) (p.free j)) = BE.point (s a) (Fin.natAdd (l+1) j) at h
      simp only [q,Retention.project,Fin.append_right,Retention.moved,Move.sample,Move.remove]
      change Fin.append (fun j => BD.point a (Fin.castAdd KD j.castSucc)) (fun j => BD.point a (Fin.natAdd (l'+1) j)) (Fin.natAdd l' (p.free j)) =
        Fin.append (fun j => BE.point (s a) (Fin.castAdd KE j.castSucc)) (fun j => BE.point (s a) (Fin.natAdd (l+1) j)) (Fin.natAdd l j)
      simpa only [Fin.append_right] using h
  have same := p.sameStage_moved (M := M) (N := N) (old := okE) (new := okD) (oldSamples := SE) (newSamples := SD)
    (ordinary := ord) (base := fun _ => rfl) chron.1 hit continuous maps ordinary
  have near : Tendsto (fun a => D.field.ordinaryInput (N.input KD (SD.choose.point a))) atTop (𝓝 D.b) := by
    rw [tendsto_pi_nhds]
    intro i
    change Tendsto (fun a => (N.input KD (SD.choose.point a)) (Fin.castAdd KD i)) atTop (𝓝 ((0 : Space (l'+1)) i))
    induction i using Fin.lastCases with
    | last => simp only [D,N,Move.input,Move.insert,RealPacketField.ordinaryInput,packetOrdinaryInput,Fin.append_left,Fin.snoc_last,Pi.zero_apply]; exact tendsto_const_nhds
    | cast i => simpa only [D,N,Move.input,Move.insert,RealPacketField.ordinaryInput,packetOrdinaryInput,Fin.append_left,Fin.snoc_castSucc,Pi.zero_apply] using (tendsto_pi_nhds.mp SD.choose.ordinary_converges i)
  have after := p.chronological_moved_near (M := M) (N := N) (old := okE) (new := okD) (oldSamples := SE) (newSamples := SD)
    (ordinary := ord) (base := fun _ => rfl) chron same kept step near maps
  have start : q.Starts s := by
    refine Or.inr ⟨after.general,after.1.formulas,after.1.leading,?_⟩
    apply Retention.firstCompared_of_primitive
    rw [E.first_afterMove M okE SE,D.first_afterMove N okD SD]
    obtain ⟨g,u,pg,sg⟩ := primitive
    exact ⟨g,u,pg,sg.1.trans kept.1.symm,sg.2.1.trans kept.2.1.symm,sg.2.2.1,sg.2.2.2.trans kept.2.2.2.symm⟩
  exact ⟨q,start,after,kept,pord,plast⟩

#print axioms section_comparison

end Hilbert16.CleanRoom.Retention
