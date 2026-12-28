import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Separation.UniformFamilies
/-!
# One join-parameter ceiling for the whole family

The finitely many earlier children carry common lower bounds of their selected collar parameters
and precisions, so one positive ceiling serves every member.
Source: 03-separation.tex:1080–1087,1336–1427 (1378–1380).
-/

noncomputable section

namespace Hilbert16.Separation

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- One positive join-parameter ceiling below the common bounds of all earlier children.
Source: 03-separation.tex:1080–1087,1336–1427. -/
theorem exists_uniform_child_epsilon {D : PacketData C} {p : Fin m} {ell : Space m}
    {P : UniformPrefixFamily D p ell} {a : ℝ} (U : UniformEarlierUpgrades P a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (U c hc).epsilon ∧ 4 * (a - c) * ε ≤ (U c hc).precision := by
  classical
  have hS : (earlierChildSet C p ell a).Finite := earlierChildSet_finite C p ell a
  -- The ceiling imposed by one earlier child.
  let cap : ℝ → ℝ := fun c =>
    if hc : c ∈ earlierChildSet C p ell a then
      min ((U c hc).epsilon / 2) ((U c hc).precision / (4 * (a - c)))
    else 1
  have hcapeq : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      cap c = min ((U c hc).epsilon / 2) ((U c hc).precision / (4 * (a - c))) := by
    intro c hc
    simp [cap, dite_eq_left hc]
  have hcappos : ∀ c (hc : c ∈ earlierChildSet C p ell a), 0 < cap c := by
    intro c hc
    have hlt : c < a := hc.2
    have h1 : 0 < (U c hc).epsilon := (U c hc).epsilon_positive
    have h2 : 0 < (U c hc).precision := (U c hc).precision_positive
    have h4 : (0 : ℝ) < 4 * (a - c) := mul_pos (by norm_num) (sub_pos.mpr hlt)
    rw [hcapeq c hc]
    exact lt_min (div_pos h1 (by norm_num)) (div_pos h2 h4)
  -- Take the minimum of one and all the finitely many child ceilings.
  let caps : Finset ℝ := insert (1 : ℝ) (hS.toFinset.image cap)
  have hcapsne : caps.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨caps.min' hcapsne, ?_, ?_⟩
  · rcases Finset.mem_insert.mp (caps.min'_mem hcapsne) with h1 | himg
    · rw [h1]
      norm_num
    · obtain ⟨c, hcF, hcEq⟩ := Finset.mem_image.mp himg
      rw [← hcEq]
      exact hcappos c (hS.mem_toFinset.mp hcF)
  · intro c hc
    have hle : caps.min' hcapsne ≤ cap c :=
      caps.min'_le (cap c) (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨c, hS.mem_toFinset.mpr hc, rfl⟩))
    have hlt : c < a := hc.2
    have hleft : cap c ≤ (U c hc).epsilon / 2 := by
      rw [hcapeq c hc]
      exact min_le_left _ _
    have hright : cap c ≤ (U c hc).precision / (4 * (a - c)) := by
      rw [hcapeq c hc]
      exact min_le_right _ _
    constructor
    · have hkey : 2 * cap c ≤ (U c hc).epsilon := by
        have h := (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp hleft
        rw [mul_comm (cap c) 2] at h
        exact h
      have hmono : 2 * caps.min' hcapsne ≤ 2 * cap c := by linarith
      exact hmono.trans hkey
    · have h4 : (0 : ℝ) < 4 * (a - c) := mul_pos (by norm_num) (sub_pos.mpr hlt)
      have hkey : 4 * (a - c) * cap c ≤ (U c hc).precision := by
        have h := (le_div_iff₀ h4).mp hright
        rw [mul_comm (cap c) (4 * (a - c))] at h
        exact h
      have hmono : 4 * (a - c) * caps.min' hcapsne ≤ 4 * (a - c) * cap c :=
        mul_le_mul_of_nonneg_left hle h4.le
      exact hmono.trans hkey

end Hilbert16.Separation
