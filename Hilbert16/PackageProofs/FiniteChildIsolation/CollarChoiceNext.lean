import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.CollarChoice
import Hilbert16.PackageProofs.FiniteChildIsolation.LeadingBuffer
import Hilbert16.PackageProofs.FiniteChildIsolation.Request
import Hilbert16.PackageProofs.FiniteChildIsolation.RequestExtension
/-!
# The collar choice of the later state of a child request

The later state chosen for the child request carries every requested label,
transition and Taylor order, and its contour parameter at band `p` is at
most the requested ceiling, so the collar choice holds there.
Source: 03-separation.tex:1080–1102.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}


theorem childCollarChoice_next {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (earlier : EarlierChildrenUpgraded G a) (ε : ℝ) (hε : 0 < ε) (hp : p.val + 1 < m)
    (hsmall : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (earlier c hc).selected.geometry.epsilon p ∧
      4 * (a - c) * ε ≤ (earlier c hc).precision) :
    ChildCollarChoice G a earlier
      (V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)) := by
  classical
  set h := V.next G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  obtain ⟨hlabels, -, -, -, -, hmaxep, htrans, -, -, htaylor, -⟩ :=
    V.requested G.history (childRequest G a ε hε) (childRequest_extension G a ε hε) (childRequest_heldDemandsKept G a ε hε hp)
  -- the state's collar parameter at the new join is at most the ceiling ε
  have hE : ((V.state h).family.test ()).geometry.epsilon p ≤ ε := by
    have h1 := ((V.state h).family.test ()).join_epsilon_guard p
    refine h1.trans ((hmaxep p).trans ?_)
    have h3 : (childRequest G a ε hε).maximumJoinEpsilon p
        = min (G.request.maximumJoinEpsilon p) ε := by simp [childRequest]
    rw [h3]
    exact min_le_right _ _
  -- the selected child label is requested on both sides
  have hself : ∀ sign : Bool,
      (sign, PacketLabel.child p (prefixCoefficients ell p) a) ∈
        (childRequest G a ε hε).labels := by
    intro sign
    refine Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl ?_)))
    cases sign <;> simp
  -- every later truncation child below the budget is requested on its side
  have hlmem : ∀ (sign : Bool) (c : ℝ),
      c ∈ C.tree.children sign p (prefixCoefficients ell p) → a < c →
      c < max 0 (childBudget a) + 1 →
      (sign, PacketLabel.child p (prefixCoefficients ell p) c) ∈ laterChildLabels C p ell a sign := by
    intro sign c hcs hac hcb
    refine Finset.mem_image.mpr ⟨c, ?_, rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, hac⟩
    exact (Set.Finite.mem_toFinset (C.tree.children_left_finite sign p
      (prefixCoefficients ell p) (max 0 (childBudget a) + 1))).mpr
      ⟨hcs, Set.mem_Iic.mpr hcb.le⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (le_max_right _ 2 : 2 ≤ (childRequest G a ε hε).taylorOrder).trans htaylor
  · intro c hc
    exact (mul_le_mul_of_nonneg_left hE (by norm_num)).trans (hsmall c hc).1
  · intro c hc
    have hca : c < a := Set.mem_Iio.mp hc.2
    exact (mul_le_mul_of_nonneg_left hE
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hca.le))).trans (hsmall c hc).2
  · intro sign
    refine ⟨childBudget a, ?_, ?_, ?_⟩
    · exact lt_of_le_of_lt (le_max_left a 0) (lt_add_one _)
    · have hmem : (⟨sign, p, prefixCoefficients ell p, childBudget a⟩ : TransitionRequest m)
          ∈ G.request.transitions ++
            [⟨true, p, prefixCoefficients ell p, childBudget a⟩,
             ⟨false, p, prefixCoefficients ell p, childBudget a⟩] := by
        cases sign <;> simp
      exact htrans _ hmem
    · intro c hcs hac hcb
      refine hlabels (Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ?_))))
      cases sign with
      | true => exact Finset.mem_union.mpr (Or.inl (hlmem true c hcs hac hcb))
      | false => exact Finset.mem_union.mpr (Or.inr (hlmem false c hcs hac hcb))
  · intro sign
    exact hlabels (hself sign)

end Hilbert16.PackageProofs.FiniteChildIsolation
