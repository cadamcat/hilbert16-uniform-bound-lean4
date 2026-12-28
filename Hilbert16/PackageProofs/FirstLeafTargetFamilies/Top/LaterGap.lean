import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.ChildRequest
import Hilbert16.Retest.PrefixSupport
/-!
# The positive gap of the finite requested later children

Only the labels in the fixed request enter the minimum. Both lateral
supports share one positive gap, including when no later child is present.
Source: 03-separation.tex:1089–1102,1335–1355.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

private theorem child_exponent_injective {p : Fin m} (α : Space p.val) {a b : ℝ}
    (h : PacketLabel.child p α a = PacketLabel.child p α b) : a = b := by
  simp only [PacketLabel.child] at h
  injection h with _ hsnoc
  have := congrFun hsnoc (Fin.last p.val)
  simpa [Fin.snoc_last] using this

/-- One positive gap serves all the later child labels of both sides. -/
theorem leaf_requested_later_gap (ν : Hilbert16.Retest.FlagExponent m)
    (R : PacketRequest m n k b) (p : Fin m) (a : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ sign t, a < t →
      (sign, PacketLabel.child p (prefixCoefficients (exponentCoordinates m ν) p) t) ∈
        R.labels → δ ≤ t - a := by
  classical
  let α := prefixCoefficients (exponentCoordinates m ν) p
  let later : Set ℝ := {t | ∃ sign, (sign, PacketLabel.child p α t) ∈ R.labels ∧ a < t}
  have hfin : later.Finite := by
    let emb : later → {x // x ∈ R.labels} := fun t =>
      ⟨(Classical.choose t.property, PacketLabel.child p α t.val),
        (Classical.choose_spec t.property).1⟩
    have hinj : Function.Injective emb := by
      intro t1 t2 hEq
      apply Subtype.ext
      exact child_exponent_injective α (congrArg Prod.snd (congrArg Subtype.val hEq))
    exact Finite.of_injective emb hinj
  by_cases hne : later.Nonempty
  · obtain ⟨bmin, hmin⟩ := hfin.isPWO.exists_minimal hne
    have hbmin := (minimal_mem_iff.mp hmin).1
    obtain ⟨sign, hlabel, habmin⟩ := hbmin
    refine ⟨bmin - a, sub_pos.mpr habmin, ?_⟩
    intro sign t hat ht
    have hmem : t ∈ later := ⟨sign, ht, hat⟩
    have hle : bmin ≤ t := by
      rcases le_total t bmin with hle | hle
      · exact le_of_eq ((minimal_mem_iff.mp hmin).2 hmem hle)
      · exact hle
    linarith
  · exact ⟨1, zero_lt_one, fun sign t hat ht => (hne ⟨t, sign, ht, hat⟩).elim⟩

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
