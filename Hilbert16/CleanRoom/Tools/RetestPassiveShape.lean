import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.RetestRegularSquare
/-! # The passive suffix preserves the last block of unknowns -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T TU : Type} {m n k MU KU NU dU q : ℕ}
  {F : FlagSignature m k} {b : Space n} {P : RealPacketField T F n b}
  {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {GU : FlagSignature MU KU} {bU : Space NU} {u : Space q}
  {YU : Fin (dU+1) → RealPacketField TU GU (NU+q) (Fin.append bU u)}
  {BU : PacketRegimeWitness (YU 0).core}

set_option backward.isDefEq.respectTransparency false in
/-- The extra ordinary variables occupy a first block. The ordinary
base of a retested square therefore has the same final unknown block. -/
theorem Retention.square_shape (HU : StageHistory source YU BU) (D : Endpoint source)
    (p : Retention HU.endpoint D) (pass : p.Passive) :
    ∃ (Tag : Type) (M K N d : ℕ) (G : FlagSignature M K) (c : Space N)
      (Y : Fin (d+1) → RealPacketField Tag G (N+q) (Fin.append c u))
      (B : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y B), H.endpoint = D := by
  have embed : Fin (NU+q) ↪ Fin D.n := p.ordinary
  have le : NU+q ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding embed
  rcases D with ⟨Tag,M,K,N,d,G,c,Y,B,H⟩
  change NU+q ≤ N at le
  obtain ⟨l,hl⟩ : ∃ l, N = l+q := ⟨N-q,(Nat.sub_add_cancel (by omega : q ≤ N)).symm⟩
  subst N
  let center : Space l := fun i => c (Fin.castAdd q i)
  have dim : NU ≤ l := by omega
  have shift : ∀ i : Fin (NU+q), (p.ordinary i).val = (l+q-(NU+q))+i.val := pass.1
  have last : ∀ j : Fin q, p.ordinary (Fin.natAdd NU j) = Fin.natAdd l j := by
    intro j
    apply Fin.ext
    rw [shift]
    simp only [Fin.val_natAdd]
    omega
  have eq : c = Fin.append center u := by
    funext j
    induction j using Fin.addCases with
    | left i => simp [center,Fin.append_left]
    | right i =>
      have sameBase := p.base (Fin.natAdd NU i)
      change c (p.ordinary (Fin.natAdd NU i)) = (Fin.append bU u) (Fin.natAdd NU i) at sameBase
      rw [last,Fin.append_right] at sameBase
      rw [Fin.append_right]
      exact sameBase
  have transport {c' : Space (l+q)} (eq : c=c') : ∃
      (Z : Fin (d+1) → RealPacketField Tag G (l+q) c')
      (W : PacketRegimeWitness (Z 0).core) (H' : StageHistory source Z W), H'.endpoint = H.endpoint := by
    subst c'
    exact ⟨Y,B,H,rfl⟩
  obtain ⟨Z,W,H',same⟩ := transport eq
  exact ⟨Tag,M,K,l,d,G,center,Z,W,H',same⟩

variable {YU₀ : Fin (dU+1) → RealPacketField TU GU (NU+1) 0}
  {BU₀ : PacketRegimeWitness (YU₀ 0).core}

set_option backward.isDefEq.respectTransparency false in
/-- For a zero section the entire retained ordinary base is zero, as
are the extra ordinary coordinates. -/
theorem Retention.zero_section_shape (HU : StageHistory source YU₀ BU₀) (D : Endpoint source)
    (p : Retention HU.endpoint D) (pass : p.Passive) :
    ∃ (Tag : Type) (M K N d : ℕ) (G : FlagSignature M K)
      (Y : Fin (d+1) → RealPacketField Tag G (N+1) 0)
      (B : PacketRegimeWitness (Y 0).core) (H : StageHistory source Y B), H.endpoint = D := by
  have embed : Fin (NU+1) ↪ Fin D.n := p.ordinary
  have le : NU+1 ≤ D.n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding embed
  rcases D with ⟨Tag,M,K,N,d,G,c,Y,B,H⟩
  change NU+1 ≤ N at le
  obtain ⟨l,hl⟩ : ∃ l, N = l+1 := ⟨N-1,(Nat.sub_add_cancel (by omega : 1 ≤ N)).symm⟩
  subst N
  have eq : c = 0 := by
    funext j
    by_cases h : j ∈ range p.ordinary
    · obtain ⟨i,rfl⟩ := h
      exact p.base i
    · exact pass.2 j h
  subst c
  exact ⟨Tag,M,K,l,d,G,Y,B,H,rfl⟩

#print axioms Retention.square_shape
#print axioms Retention.zero_section_shape

end Hilbert16.CleanRoom
