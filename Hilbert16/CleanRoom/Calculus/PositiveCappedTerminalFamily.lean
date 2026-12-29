import Hilbert16.Separation.Pending.UniformTerminalFamily
import Hilbert16.CleanRoom.Calculus.TerminalSourceAt
/-!
# The uniform terminal isolation below an angle cap at the last band

The terminal request with its join parameter at the last band at most a given cap; the request without the cap
refines it, so the facts of the terminal request pass to the requests reached from the capped one. Along a uniform
prefix family at the last band, the successor family at the capped request gives one controlled terminal family as in
`exists_uniform_terminal_family`, with angles at most those of the family's request and at most the cap at the last
band, its next tests the members of a successor of the family's source, and the prefix labels of every band in their
requests.
Source: 03-separation.tex:106–112,435–500,1118–1147,1226–1238,1335–1374,1410–1427.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint Hilbert16.CleanRoom
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

section Capped

variable {R : PacketRequest m n k b} {p : Fin m} {ell : Space m} {a : ℝ} {room : OrdinaryRoom n b} {ε : ℝ}
  {hε : 0 < ε}

end Capped

private theorem terminalWindow_of_heq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {T' : PacketTest F n b R'} {H : RateThreshold m} {u : ℝ}
    (hR : R = R') (ht : HEq T T') (h : T'.InWindow H u) : T.InWindow H u := by
  subst hR
  rwa [eq_of_heq ht]

private theorem samePacketPath_of_heq_ends {R₀ R₁ R₂ R₃ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    {T₂ : PacketTest F n b R₂} {T₃ : PacketTest F n b R₃}
    (e₀ : R₀ = R₁) (h₀ : HEq T₀ T₁) (h : SamePacketPath T₁ T₂)
    (e₁ : R₃ = R₂) (h₁ : HEq T₃ T₂) : SamePacketPath T₀ T₃ := by
  cases e₀
  cases e₁
  rw [eq_of_heq h₀, eq_of_heq h₁]
  exact h

private theorem samePacketPath_of_heq_family {R₀ R₁ R₂ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    {T₂ : PacketTest F n b R₂}
    (h : SamePacketPath T₀ T₂) (e : R₁ = R₂) (h₁ : HEq T₁ T₂) :
    SamePacketPath T₀ T₁ := by
  cases e
  obtain rfl := eq_of_heq h₁
  exact h

private theorem samePacketPath_trans {R₁ R₂ R₃ : PacketRequest m n k b}
    {T₁ : PacketTest F n b R₁} {T₂ : PacketTest F n b R₂}
    {T₃ : PacketTest F n b R₃}
    (h₁₂ : SamePacketPath T₁ T₂) (h₂₃ : SamePacketPath T₂ T₃) :
    SamePacketPath T₁ T₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1,
   h₁₂.2.2.1.trans h₂₃.2.2.1, h₁₂.2.2.2.1.trans h₂₃.2.2.2.1,
   h₁₂.2.2.2.2.1.trans h₂₃.2.2.2.2.1,
   h₁₂.2.2.2.2.2.trans h₂₃.2.2.2.2.2⟩

private theorem samePacketPath_refl {R : PacketRequest m n k b} (T : PacketTest F n b R) :
    SamePacketPath T T :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem anchor_le_of_heq_ends {R₀ R₁ R₂ R₃ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    {T₂ : PacketTest F n b R₂} {T₃ : PacketTest F n b R₃}
    (e₀ : R₀ = R₁) (h₀ : HEq T₀ T₁) (h : T₁.workingAnchor ≤ T₂.workingAnchor)
    (e₁ : R₃ = R₂) (h₁ : HEq T₃ T₂) : T₀.workingAnchor ≤ T₃.workingAnchor := by
  cases e₀
  cases e₁
  rw [eq_of_heq h₀, eq_of_heq h₁]
  exact h

private theorem successor_join_of_heq_ends {R₀ R₁ R₂ R₃ : PacketRequest m n k b}
    {T₀ : PacketTest F n b R₀} {T₁ : PacketTest F n b R₁}
    {T₂ : PacketTest F n b R₂} {T₃ : PacketTest F n b R₃}
    (sign : Bool) (j : Fin m) (e₀ : R₀ = R₁) (h₀ : HEq T₀ T₁)
    (h : T₂.geometry.epsilon j = T₁.geometry.epsilon j ∧
      (∀ u, (T₂.geometry.room sign j).start < u → (T₁.geometry.room sign j).start < u →
        (T₂.geometry.room sign j).good u = (T₁.geometry.room sign j).good u))
    (e₁ : R₃ = R₂) (h₁ : HEq T₃ T₂) :
    T₃.geometry.epsilon j = T₀.geometry.epsilon j ∧
      (∀ u, (T₃.geometry.room sign j).start < u → (T₀.geometry.room sign j).start < u →
        (T₃.geometry.room sign j).good u = (T₀.geometry.room sign j).good u) := by
  cases e₀
  cases e₁
  rw [eq_of_heq h₀, eq_of_heq h₁]
  constructor
  · exact h.1
  · intro u hnext hprevious
    exact h.2 u hnext hprevious

end Hilbert16.Separation
