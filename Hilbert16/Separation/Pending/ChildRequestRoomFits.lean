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
import Hilbert16.Separation.ChildRequestAt
/-!
# A child request fits a room inside the background children's coefficient domains

At a band before the last, the child request adds terminal labels only through the zero-prefix
children of the background trees at the last band (the background truncations of its new
transitions); its own child labels and primitive children lie one band later and are not terminal.
So a room whose closure lies in a set inside those finitely many coefficient domains fits it.
Source: 03-separation.tex:91–98,1065–1111,1146–1162; 04-calculus.tex:46–77.
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A child request at a band before the last fits every room whose closure lies in a set inside
the coefficient domains of the background trees' zero-prefix children at the last band, below the
truncation bound of any exponent `B ≥ a`, and in the item domains that the child request adds.
Source: 03-separation.tex:91–98,1065–1111,1146–1162; 04-calculus.tex:46–77. -/
theorem childRequestAt_roomFits (R : PacketRequest m n k b) {p : Fin m} (hp : p.val + 1 < m)
    (ell : Space m) (a ε : ℝ) (hε : 0 < ε) {K : Set (ComplexSpace n)}
    (hK : closure R.ordinary.larger ⊆ K) {B : ℝ} (hB : a ≤ B)
    (hbackground : ∀ (l : Fin m) sign c,
      c ∈ (C.backgroundAtlas l).tree.children sign (packetLastBand C) 0 →
      c ≤ max 0 (childBudget B) + 1 →
      K ⊆ (C.coefficient sign (Function.update (0 : Space m) (packetLastBand C) c)).domain)
    (hitems : ∀ U, PacketRequest.NewItemDomain C R (childRequestAt C R p ell a ε hε) U → K ⊆ U) :
    OrdinaryRoomFits C R (childRequestAt C R p ell a ε hε) := by
  refine ⟨?_, fun U hU hnot => absurd hU hnot, fun U hU => hK.trans (hitems U hU)⟩
  intro sign α hterminal hnew
  rcases hnew with ⟨hlabel, hlabelold⟩ |
      ⟨u, hu, huseold, husign, hulabel⟩ |
      ⟨t, ht, htold, c, hc, hcase⟩
  · change (sign, α) ∈ (childRequestAt C R p ell a ε hε).labels at hlabel
    simp only [childRequestAt] at hlabel
    rcases Finset.mem_union.mp hlabel with hlabel | hadded
    · exact False.elim (hlabelold hlabel)
    · rcases Finset.mem_union.mp hadded with hpairs | hlater
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hpairs
        rcases hpairs with hpairs | hpairs
        · cases hpairs
          have hnot : (PacketLabel.child p (prefixCoefficients ell p) a).1 ≠ Fin.last m := by
            intro heq
            have hv := congrArg Fin.val heq
            change p.val + 1 = m at hv
            omega
          exact False.elim (hnot hterminal)
        · cases hpairs
          have hnot : (PacketLabel.child p (prefixCoefficients ell p) a).1 ≠ Fin.last m := by
            intro heq
            have hv := congrArg Fin.val heq
            change p.val + 1 = m at hv
            omega
          exact False.elim (hnot hterminal)
      · rcases Finset.mem_union.mp hlater with htrue | hfalse
        · rcases Finset.mem_image.mp htrue with ⟨c, hc, hpair⟩
          have hα : α = PacketLabel.child p (prefixCoefficients ell p) c :=
            (congrArg Prod.snd hpair).symm
          rw [hα] at hterminal
          have hnot : (PacketLabel.child p (prefixCoefficients ell p) c).1 ≠ Fin.last m := by
            intro heq
            have hv := congrArg Fin.val heq
            change p.val + 1 = m at hv
            omega
          exact False.elim (hnot hterminal)
        · rcases Finset.mem_image.mp hfalse with ⟨c, hc, hpair⟩
          have hα : α = PacketLabel.child p (prefixCoefficients ell p) c :=
            (congrArg Prod.snd hpair).symm
          rw [hα] at hterminal
          have hnot : (PacketLabel.child p (prefixCoefficients ell p) c).1 ≠ Fin.last m := by
            intro heq
            have hv := congrArg Fin.val heq
            change p.val + 1 = m at hv
            omega
          exact False.elim (hnot hterminal)
  · change u ∈ R.domainUses at hu
    exact False.elim (huseold hu)
  · change t ∈ R.transitions ++
      [⟨true, p, prefixCoefficients ell p, childBudget a⟩,
        ⟨false, p, prefixCoefficients ell p, childBudget a⟩] at ht
    rcases List.mem_append.mp ht with hold | hnewt
    · exact False.elim (htold hold)
    · simp at hnewt
      rcases hnewt with hteq | hteq
      all_goals
        subst t
        have hca : childBudget a ≤ childBudget B := by
          unfold childBudget
          exact add_le_add (max_le_max hB le_rfl) le_rfl
        have hbudget : max 0 (childBudget a) + 1 ≤ max 0 (childBudget B) + 1 := by
          exact add_le_add (max_le_max le_rfl hca) le_rfl
        have hbound : c ≤ max 0 (childBudget B) + 1 :=
          (le_of_lt hc).trans hbudget
        rcases hcase with ⟨_, _, hα⟩ | ⟨j, l, hchild, hα⟩
        · rw [hα] at hterminal
          have hnot : (PacketLabel.child p (prefixCoefficients ell p) c).1 ≠ Fin.last m := by
            intro heq
            have hv := congrArg Fin.val heq
            change p.val + 1 = m at hv
            omega
          exact False.elim (hnot hterminal)
        · have hterminalChild :
              (PacketLabel.child j (0 : Space j.val) c).1 = Fin.last m := by
            rw [← hα]
            exact hterminal
          have hjm : j.val + 1 = m := by
            simpa [PacketLabel.child] using congrArg Fin.val hterminalChild
          have hj : j = packetLastBand C := by
            apply Fin.ext
            have hl := packetLastBand_last C
            omega
          subst j
          cases hα
          have hexp : PacketLabel.terminalExponent
              (PacketLabel.child (packetLastBand C) (0 : Space (packetLastBand C).val) c)
              hterminal =
              Function.update (0 : Space m) (packetLastBand C) c := by
            funext i
            simp only [PacketLabel.terminalExponent, PacketLabel.child]
            by_cases hi : i = packetLastBand C
            · subst i
              simp [Fin.snoc, Function.update]
            · have hilt : i.val < (packetLastBand C).val := by
                have hi' := i.isLt
                have hl := packetLastBand_last C
                omega
              simp [Fin.snoc, hilt, Function.update, hi]
          rw [hexp]
          exact hK.trans (hbackground l sign c hchild hbound)

end Hilbert16.Separation
