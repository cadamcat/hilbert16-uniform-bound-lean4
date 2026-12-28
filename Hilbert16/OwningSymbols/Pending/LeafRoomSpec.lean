import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.LooseRequestControls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OwningSymbols.LeafRoom
import Hilbert16.PacketCalculus.RoomCut
import Hilbert16.Retest.FormalArray
/-!
# Requests with ordinary rooms inside the terminal coefficient domains

Source: 03-separation.tex:91–112; 04-calculus.tex:90–109.
-/

noncomputable section

namespace Hilbert16.OwningSymbols

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem foldr_min_le_of_mem {l : List ℝ} {a z : ℝ} (ha : a ∈ l) :
    l.foldr min z ≤ a := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    simp only [List.mem_cons] at ha
    simp only [List.foldr_cons]
    rcases ha with rfl | ha
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih ha)

private theorem foldr_min_le_init (l : List ℝ) (z : ℝ) : l.foldr min z ≤ z := by
  induction l with
  | nil => exact le_rfl
  | cons _ l ih =>
    simp only [List.foldr_cons]
    exact (min_le_right _ _).trans ih

private theorem le_foldr_min {l : List ℝ} {z c : ℝ} (hz : c ≤ z) (hl : ∀ a ∈ l, c ≤ a) :
    c ≤ l.foldr min z := by
  induction l with
  | nil => exact hz
  | cons a l ih =>
    simp only [List.foldr_cons]
    exact le_min (hl a (by simp)) (ih fun x hx => hl x (List.mem_cons_of_mem a hx))

private theorem requestRadius_le_labelRadius (V : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) {x : Bool × PacketLabel m} (hx : x ∈ R.labels) :
    requestRadius V R ≤ labelRadius V x := by
  unfold requestRadius
  exact foldr_min_le_of_mem (List.mem_map.mpr ⟨x, Finset.mem_toList.mpr hx, rfl⟩)

private theorem requestRadius_le_one (V : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) : requestRadius V R ≤ 1 := by
  unfold requestRadius
  exact foldr_min_le_init _ _

/-- More labels can only lower the least label radius. -/
private theorem requestRadius_le_of_subset (V : PacketAtlas Tag F n b)
    {L R : PacketRequest m n k b} (hLR : L.labels ⊆ R.labels) :
    requestRadius V R ≤ requestRadius V L := by
  unfold requestRadius
  refine le_foldr_min (requestRadius_le_one V R) ?_
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  exact requestRadius_le_labelRadius V R (hLR (Finset.mem_toList.mp hx))

private theorem labelRadius_leaf (V : PacketAtlas Tag F n b) (sign : Bool) (ν : Space m) :
    labelRadius V (sign, PacketLabel.leaf m ν) =
      domainRadius b (V.coefficient sign ν).domain := by
  unfold labelRadius
  split_ifs with hv
  · apply congrArg (fun ν' => domainRadius b (V.coefficient sign ν').domain)
    funext j
    exact congr_arg (PacketLabel.leaf m ν).2 (Fin.ext rfl)
  · exact absurd (Fin.val_last m) hv

/-- An open neighbourhood of the germ point supplies a triple closed ball. -/
private theorem domainRadius_closedBall_subset (D : Set (ComplexSpace n)) (hD : IsOpen D)
    (hb : germPoint b ∈ D) :
    Metric.closedBall (germPoint b) (3 * domainRadius b D) ⊆ D := by
  have hex : ∃ r : ℝ, 0 < r ∧ Metric.closedBall (germPoint b) (3 * r) ⊆ D := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD (germPoint b) hb
    refine ⟨(ε / 2) / 3, div_pos (half_pos hε) (by linarith), ?_⟩
    have h3r : 3 * ((ε / 2) / 3) = ε / 2 := by
      rw [mul_div_assoc']
      exact mul_div_cancel_left₀ (ε / 2) three_ne_zero
    have hlt : 3 * ((ε / 2) / 3) < ε := by
      rw [h3r]
      exact half_lt_self hε
    exact (Metric.closedBall_subset_ball hlt).trans hball
  unfold domainRadius
  split_ifs with h
  · exact h.choose_spec.2
  · exact absurd hex h

private theorem cut_proof_irrel (O : OrdinaryRoom n b) (ρ : ℝ) (h₁ h₂ : 0 < ρ) :
    OrdinaryRoom.cut O ρ h₁ = OrdinaryRoom.cut O ρ h₂ := by
  unfold OrdinaryRoom.cut
  congr

private theorem packetRequest_eq_of_data {A B : PacketRequest m n k b}
    (hlabels : A.labels = B.labels)
    (hjoins : A.retainedJoins = B.retainedJoins)
    (huses : A.domainUses = B.domainUses)
    (hside : A.minimumSideWeight = B.minimumSideWeight)
    (heps : A.maximumJoinEpsilon = B.maximumJoinEpsilon)
    (hderiv : A.derivatives = B.derivatives)
    (htrans : A.transitions = B.transitions)
    (hnorm : A.normalizations = B.normalizations)
    (hjet : A.jetOrder = B.jetOrder)
    (htaylor : A.taylorOrder = B.taylorOrder)
    (hback : A.backstep = B.backstep)
    (hang : A.angularBufferPowers = B.angularBufferPowers)
    (hsafe : A.safeIntervalLength = B.safeIntervalLength)
    (hcollar : A.collarWindowConstant = B.collarWindowConstant)
    (hord : A.ordinary = B.ordinary)
    (hreq : A.ordinaryDomainRequirements = B.ordinaryDomainRequirements) : A = B := by
  rcases A with ⟨a_labels, a_joins, a_uses, a_side, a_side_pos, a_eps, a_eps_pos, a_deriv,
    a_deriv_sub, a_trans, a_norm, a_jet, a_tay, a_back, a_back_nn, a_ang, a_safe, a_safe_pos,
    a_collar, a_collar_pos, a_ord, a_req⟩
  rcases B with ⟨b_labels, b_joins, b_uses, b_side, b_side_pos, b_eps, b_eps_pos, b_deriv,
    b_deriv_sub, b_trans, b_norm, b_jet, b_tay, b_back, b_back_nn, b_ang, b_safe, b_safe_pos,
    b_collar, b_collar_pos, b_ord, b_req⟩
  subst hlabels hjoins huses hside heps hderiv htrans hnorm hjet htaylor hback hang hsafe
    hcollar hord hreq
  congr

private theorem leafRoomRequest_controls (V : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) : RequestControlsLoose (leafRoomRequest V R) R where
  retainedJoins := rfl
  derivatives := subset_rfl
  minimumSideWeight := rfl
  maximumJoinEpsilon := rfl
  normalizations := rfl
  jetOrder := le_rfl
  taylorOrder := le_rfl
  backstep := rfl
  angularBufferPowers := rfl
  safeIntervalLength := rfl
  collarWindowConstant := rfl

private theorem leafRoomRequest_raiseSideWeight (V : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) (W : ℝ) :
    leafRoomRequest V (R.raiseSideWeight W) = (leafRoomRequest V R).raiseSideWeight W := by
  apply packetRequest_eq_of_data
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact cut_proof_irrel R.ordinary (requestRadius V R)
      (requestRadius_pos V (R.raiseSideWeight W)) (requestRadius_pos V R)
  · rfl

private theorem leafRoomRequest_growth (V : PacketAtlas Tag F n b)
    {L R : PacketRequest m n k b} (h : L.GrowthExtension R) :
    (leafRoomRequest V L).GrowthExtension (leafRoomRequest V R) := by
  rcases h.refines with ⟨hlab, hjoin, hder, huse, hside, heps, htrans, hnorm, hjet, htay, hback,
    hsm, hlg, hrq⟩
  have hρ : requestRadius V R ≤ requestRadius V L := requestRadius_le_of_subset V hlab
  have h2 : 2 * requestRadius V R ≤ 2 * requestRadius V L :=
    mul_le_mul_of_nonneg_left hρ (by linarith)
  refine ⟨?_, h.retainedJoins, h.derivatives, h.maximumJoinEpsilon, h.normalizations, h.jetOrder,
    h.taylorOrder, h.backstep, h.angularBufferPowers, h.safeIntervalLength,
    h.collarWindowConstant⟩
  refine ⟨hlab, hjoin, hder, huse, hside, heps, htrans, hnorm, hjet, htay, hback, ?_, ?_, hrq⟩
  · simpa [leafRoomRequest, OrdinaryRoom.cut, Hilbert16.PacketCalculus.ordinaryRoomCut, germPoint] using
      Set.inter_subset_inter hsm (Metric.ball_subset_ball hρ)
  · simpa [leafRoomRequest, OrdinaryRoom.cut, Hilbert16.PacketCalculus.ordinaryRoomCut, germPoint] using
      Set.inter_subset_inter hlg (Metric.ball_subset_ball h2)

private theorem leafRoomRequest_terminal (V : PacketAtlas Tag F n b)
    (R : PacketRequest m n k b) (sign : Bool) (ν : Space m)
    (hmem : (sign, PacketLabel.leaf m ν) ∈ R.labels) :
    ∃ ρ : ℝ, 0 < ρ ∧
      (leafRoomRequest V R).ordinary.larger ⊆ Metric.ball (germPoint b) (2 * ρ) ∧
      Metric.closedBall (germPoint b) (3 * ρ) ⊆ (V.coefficient sign ν).domain := by
  let D := (V.coefficient sign ν).domain
  have hD : Metric.closedBall (germPoint b) (3 * domainRadius b D) ⊆ D :=
    domainRadius_closedBall_subset D (V.coefficient sign ν).domain_open
      (V.coefficient sign ν).contains_germ
  refine ⟨domainRadius b D, domainRadius_pos b D, ?_, hD⟩
  have hle : requestRadius V R ≤ domainRadius b D := by
    rw [← labelRadius_leaf V sign ν]
    exact requestRadius_le_labelRadius V R hmem
  have hroom : (leafRoomRequest V R).ordinary.larger ⊆
      Metric.ball (germPoint b) (2 * requestRadius V R) :=
    Set.inter_subset_right
  exact hroom.trans (Metric.ball_subset_ball (mul_le_mul_of_nonneg_left hle (by linarith)))

/- Proof sketch. Only the ordinary room changes (`leafRoomRequest`, `OrdinaryRoom.cut`).
(1) Every control field is that of `R` (`RequestControlsLoose` field by field, `rfl`/`le_rfl`).
(2) `raiseSideWeight` changes no label, so `requestRadius` is unchanged: `rfl` after unfolding.
(3) If `L.GrowthExtension R` then `L.labels ⊆ R.labels`, so the least radius over `R`'s
labels is at most that over `L`'s (`List.foldr min`, membership through `Finset.mem_toList`),
the cut balls of `R` lie in those of `L`, and `R`'s rooms lie in `L`'s (`refines`); every
other field of `GrowthExtension` is that of the given extension.
(4) For a terminal label, `requestRadius V R ≤ labelRadius V x = domainRadius b D`
(`List.foldr min` over a member), `ρ := domainRadius b D`; the larger cut room lies in
`ball (germPoint b) (2 * requestRadius V R) ⊆ ball _ (2 * ρ)`; and the triple closed ball lies
in `D` by `Exists.choose_spec` of `domainRadius` (the existence: `D` is open and contains
`germPoint b` by `contains_germ`, `Metric.isOpen_iff`, take a third of the radius, `closedBall`
inside the open ball of a slightly larger radius). -/
/-- The cut request is a loose preparation of the same controls, commutes with raising the
side weight and preserves growth extensions, and its larger ordinary room lies in a ball
whose triple closed ball is inside the coefficient domain of every terminal label.
Source: 03-separation.tex:91–112; 04-calculus.tex:90–109. -/
theorem leafRoomRequest_spec (V : PacketAtlas Tag F n b) :
    (∀ R : PacketRequest m n k b, RequestControlsLoose (leafRoomRequest V R) R) ∧
    (∀ (R : PacketRequest m n k b) (W : ℝ),
      leafRoomRequest V (R.raiseSideWeight W) = (leafRoomRequest V R).raiseSideWeight W) ∧
    (∀ L R : PacketRequest m n k b, L.GrowthExtension R →
      (leafRoomRequest V L).GrowthExtension (leafRoomRequest V R)) ∧
    (∀ (R : PacketRequest m n k b) sign (ν : Space m), (sign, PacketLabel.leaf m ν) ∈ R.labels →
      ∃ ρ : ℝ, 0 < ρ ∧
        (leafRoomRequest V R).ordinary.larger ⊆ Metric.ball (germPoint b) (2 * ρ) ∧
        Metric.closedBall (germPoint b) (3 * ρ) ⊆ (V.coefficient sign ν).domain) := by
  refine ⟨fun R => leafRoomRequest_controls V R, fun R W => leafRoomRequest_raiseSideWeight V R W,
    fun L R h => leafRoomRequest_growth V h, fun R sign ν hmem =>
      leafRoomRequest_terminal V R sign ν hmem⟩

end Hilbert16.OwningSymbols
