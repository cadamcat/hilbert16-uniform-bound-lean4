import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.FirstLeaf
import Hilbert16.Blueprint.FlagCalculus.FirstLeafData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.RootTargets.RootRequest
import Hilbert16.Separation.ChildRequest
import Hilbert16.Separation.TerminalRequestAt
/-!
# The terminal request fits a room inside its terminal coefficient domains

At the last band, the terminal request adds the selected terminal collar use and the
transitions whose primitive and background truncation children are terminal. A room whose closure lies in a set inside those finitely many
coefficient domains fits it.
Source: 03-separation.tex:91–98,1094–1099,1118–1162; 04-calculus.tex:46–77.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

private theorem terminalExponent_child_update {m : ℕ} (ell : Space m) (p : Fin m)
    (hp : p.val + 1 = m) (c : ℝ) :
    PacketLabel.terminalExponent (PacketLabel.child p (prefixCoefficients ell p) c)
        (by
          apply Fin.ext
          change p.val + 1 = m
          exact hp) = Function.update ell p c := by
  funext i
  have hi : i.val < p.val + 1 := by omega
  let i' : Fin (p.val + 1) := ⟨i.val, hi⟩
  change (Fin.snoc (prefixCoefficients ell p) c : Space (p.val + 1)) i' =
    Function.update ell p c i
  by_cases hip : i.val = p.val
  · have hlast : i' = Fin.last p.val := by
      apply Fin.ext
      simp [i', Fin.val_last, hip]
    rw [hlast]
    have hieq : i = p := Fin.ext hip
    rw [hieq]
    simp only [Fin.snoc_last, Function.update_self]
  · have hip' : i.val < p.val := by omega
    let j : Fin p.val := ⟨i.val, hip'⟩
    have hij : i' = j.castSucc := by
      apply Fin.ext
      rfl
    rw [hij, Fin.snoc_castSucc]
    simp only [prefixCoefficients]
    have hji : (⟨j.val, lt_trans j.isLt p.isLt⟩ : Fin m) = i := by
      apply Fin.ext
      rfl
    rw [hji]
    have hne : i ≠ p := by
      intro heq
      exact hip (congrArg Fin.val heq)
    simp [Function.update_of_ne, hne]

private theorem selected_child_bound (a : ℝ) :
    a ≤ max 0 (childBudget a) + 1 := by
  unfold childBudget
  have ha : a ≤ max a 0 := le_max_left _ _
  have hb : max a 0 + 1 ≤ max 0 (max a 0 + 1) := le_max_right _ _
  linarith

private theorem terminalExponent_child_zero_update {m : ℕ} (p : Fin m)
    (hp : p.val + 1 = m) (c : ℝ) :
    PacketLabel.terminalExponent (PacketLabel.child p (0 : Space p.val) c)
        (by
          apply Fin.ext
          change p.val + 1 = m
          exact hp) = Function.update (0 : Space m) p c := by
  funext i
  have hi : i.val < p.val + 1 := by omega
  let i' : Fin (p.val + 1) := ⟨i.val, hi⟩
  change (Fin.snoc (0 : Space p.val) c : Space (p.val + 1)) i' =
    Function.update (0 : Space m) p c i
  by_cases hip : i.val = p.val
  · have hlast : i' = Fin.last p.val := by
      apply Fin.ext
      simp [i', Fin.val_last, hip]
    rw [hlast]
    have hieq : i = p := Fin.ext hip
    rw [hieq]
    simp only [Fin.snoc_last, Function.update_self]
  · have hip' : i.val < p.val := by omega
    let j : Fin p.val := ⟨i.val, hip'⟩
    have hij : i' = j.castSucc := by
      apply Fin.ext
      rfl
    rw [hij, Fin.snoc_castSucc]
    have hne : i ≠ p := by
      intro heq
      exact hip (congrArg Fin.val heq)
    simp [Function.update_of_ne, hne]

/-- The terminal request at the last band fits every room whose closure lies in a set inside the
coefficient domains of the selected terminal coefficient, of the primitive children up to the
truncation bound, of the background trees' zero-prefix children at the last band up to it, and
in the item domains that the terminal request adds.
Source: 03-separation.tex:91–98,1094–1099,1118–1162; 04-calculus.tex:46–77. -/
theorem terminalRequestAt_roomFits (R : PacketRequest m n k b) (ell : Space m)
    (room : OrdinaryRoom n b) {K : Set (ComplexSpace n)} (hK : closure R.ordinary.larger ⊆ K)
    (hprimitive : ∀ sign c, (c = ell (packetLastBand C) ∨
        c ∈ C.tree.children sign (packetLastBand C) (prefixCoefficients ell (packetLastBand C))) →
      c ≤ max 0 (childBudget (ell (packetLastBand C))) + 1 →
      K ⊆ (C.coefficient sign (Function.update ell (packetLastBand C) c)).domain)
    (hbackground : ∀ (l : Fin m) sign c,
      c ∈ (C.backgroundAtlas l).tree.children sign (packetLastBand C) 0 →
      c ≤ max 0 (childBudget (ell (packetLastBand C))) + 1 →
      K ⊆ (C.coefficient sign (Function.update (0 : Space m) (packetLastBand C) c)).domain)
    (hitems : ∀ U, PacketRequest.NewItemDomain C R
      (terminalRequestAt C R (packetLastBand C) ell (ell (packetLastBand C)) room) U → K ⊆ U) :
    OrdinaryRoomFits C R
      (terminalRequestAt C R (packetLastBand C) ell (ell (packetLastBand C)) room) := by
  refine ⟨?_, fun U hU hnot => absurd hU hnot, fun U hU => hK.trans (hitems U hU)⟩
  let last := packetLastBand C
  have hlast : last.val + 1 = m := packetLastBand_last C
  rintro sign α hterminal (⟨hl, hold⟩ | ⟨u, hu, hnew, hfields⟩ |
    ⟨t, ht, hnew, c, hcBound, hcase⟩)
  · exact (hold hl).elim
  · rcases hfields with ⟨husign, hulabel⟩
    cases u with
    | mk usign ulabel unode uowner uregion =>
      simp only [terminalRequestAt] at hu hnew ⊢
      rcases List.mem_append.mp hu with hu | hu
      · exact (hnew hu).elim
      · rcases List.mem_cons.mp hu with hu | hu
        · simp only [PacketDomainUse.mk.injEq] at hu
          rcases hu with ⟨rfl, rfl, rfl, rfl, rfl⟩
          subst sign
          subst α
          have hdom := hprimitive true (ell last) (Or.inl rfl)
            (selected_child_bound (ell last))
          rw [terminalExponent_child_update ell last hlast (ell last)]
          exact hK.trans hdom
        · rcases List.mem_cons.mp hu with hu | hnil
          · simp only [PacketDomainUse.mk.injEq] at hu
            rcases hu with ⟨rfl, rfl, rfl, rfl, rfl⟩
            subst sign
            subst α
            have hdom := hprimitive false (ell last) (Or.inl rfl)
              (selected_child_bound (ell last))
            rw [terminalExponent_child_update ell last hlast (ell last)]
            exact hK.trans hdom
          · exact False.elim (List.not_mem_nil hnil)
  · cases t
    simp only [terminalRequestAt] at ht hnew ⊢
    rcases List.mem_append.mp ht with ht | ht
    · exact (hnew ht).elim
    · rcases List.mem_cons.mp ht with ht | ht
      · simp only [TransitionRequest.mk.injEq] at ht
        rcases ht with ⟨rfl, rfl, rfl, rfl⟩
        rcases hcase with hprimitiveCase | ⟨j, l, hc, hlabelEq⟩
        · rcases hprimitiveCase with ⟨hsign, hc, rfl⟩
          subst sign
          have hcBound' : c ≤ max 0 (childBudget (ell last)) + 1 := by
            exact hcBound.le
          have hdom := hprimitive true c (Or.inr hc) hcBound'
          have hα : PacketLabel.terminalExponent
              (PacketLabel.child last (prefixCoefficients ell last) c)
              (by
                apply Fin.ext
                change last.val + 1 = m
                exact hlast) = Function.update ell last c :=
            terminalExponent_child_update ell last hlast c
          rw [hα]
          exact hK.trans hdom
        · have hj : j = last := by
            have hval := congrArg Fin.val hterminal
            simp only [hlabelEq, PacketLabel.child, Fin.val_last] at hval
            apply Fin.ext
            have hlast' := hlast
            simp only [last] at hlast'
            omega
          subst j
          have hcBound' : c ≤ max 0 (childBudget (ell last)) + 1 := by
            exact hcBound.le
          have hdom := hbackground l sign c hc hcBound'
          subst α
          rw [terminalExponent_child_zero_update last hlast c]
          exact hK.trans hdom
      · rcases List.mem_cons.mp ht with ht | hnil
        · simp only [TransitionRequest.mk.injEq] at ht
          rcases ht with ⟨rfl, rfl, rfl, rfl⟩
          rcases hcase with hprimitiveCase | ⟨j, l, hc, hlabelEq⟩
          · rcases hprimitiveCase with ⟨hsign, hc, rfl⟩
            subst sign
            have hcBound' : c ≤ max 0 (childBudget (ell last)) + 1 := by
              exact hcBound.le
            have hdom := hprimitive false c (Or.inr hc) hcBound'
            have hα : PacketLabel.terminalExponent
                (PacketLabel.child last (prefixCoefficients ell last) c)
                (by
                  apply Fin.ext
                  change last.val + 1 = m
                  exact hlast) = Function.update ell last c :=
              terminalExponent_child_update ell last hlast c
            rw [hα]
            exact hK.trans hdom
          · have hj : j = last := by
              have hval := congrArg Fin.val hterminal
              simp only [hlabelEq, PacketLabel.child, Fin.val_last] at hval
              apply Fin.ext
              have hlast' := hlast
              simp only [last] at hlast'
              omega
            subst j
            have hcBound' : c ≤ max 0 (childBudget (ell last)) + 1 := by
              exact hcBound.le
            have hdom := hbackground l sign c hc hcBound'
            subst α
            rw [terminalExponent_child_zero_update last hlast c]
            exact hK.trans hdom
        · exact False.elim (List.not_mem_nil hnil)

end Hilbert16.Separation
