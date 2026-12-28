import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.FiniteChildIsolation.Request
/-!
# The join-parameter ceiling of a child request

One positive ceiling lies below half of every earlier child's contour
parameter at band `p` and below every earlier child's precision divided by
`4 (a − c)`: the earlier children are finitely many.
Source: 03-separation.tex:1080–1087.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FiniteChildIsolation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

/-- One positive join-parameter ceiling lies below half of every earlier
child's contour parameter at band `p` and below every earlier child's
precision divided by `4 (a − c)`, because the earlier children are finitely
many. Source: 03-separation.tex:1080–1087. -/
theorem exists_child_epsilon {p : Fin m} {ell : Space m} (G : SelectedCoupledPrefix V p ell)
    (a : ℝ) (earlier : EarlierChildrenUpgraded G a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c (hc : c ∈ earlierChildSet C p ell a),
      2 * ε ≤ (earlier c hc).selected.geometry.epsilon p ∧
      4 * (a - c) * ε ≤ (earlier c hc).precision := by
  classical
  have hS : (earlierChildSet C p ell a).Finite := earlierChildSet_finite C p ell a
  -- the ceiling imposed by one earlier child: half its band-`p` contour
  -- parameter, or its precision over `4 (a − c)`
  let cap : ℝ → ℝ := fun c =>
    if hc : c ∈ earlierChildSet C p ell a then
      min ((earlier c hc).selected.geometry.epsilon p / 2)
        ((earlier c hc).precision / (4 * (a - c)))
    else 1
  have hcapeq : ∀ c (hc : c ∈ earlierChildSet C p ell a),
      cap c = min ((earlier c hc).selected.geometry.epsilon p / 2)
        ((earlier c hc).precision / (4 * (a - c))) := by
    intro c hc
    simp [cap, dite_eq_left hc]
  have hcappos : ∀ c (hc : c ∈ earlierChildSet C p ell a), 0 < cap c := by
    intro c hc
    have hlt : c < a := hc.2
    have h1 : 0 < (earlier c hc).selected.geometry.epsilon p :=
      (earlier c hc).selected.geometry.epsilon_positive p
    have h2 : 0 < (earlier c hc).precision := (earlier c hc).precision_positive
    have h4 : (0 : ℝ) < 4 * (a - c) := mul_pos (by norm_num) (sub_pos.mpr hlt)
    rw [hcapeq c hc]
    exact lt_min (div_pos h1 (by norm_num)) (div_pos h2 h4)
  -- the smallest ceiling over the finitely many earlier children, capped at one
  let F : Finset ℝ := insert (1 : ℝ) (hS.toFinset.image cap)
  have hFne : F.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨F.min' hFne, ?_, ?_⟩
  · rcases Finset.mem_insert.mp (F.min'_mem hFne) with h1 | himg
    · rw [h1]; norm_num
    · obtain ⟨c, hcF, hcEq⟩ := Finset.mem_image.mp himg
      rw [← hcEq]
      exact hcappos c (hS.mem_toFinset.mp hcF)
  · intro c hc
    have hle : F.min' hFne ≤ cap c :=
      F.min'_le (cap c) (Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨c, hS.mem_toFinset.mpr hc, rfl⟩))
    have hlt : c < a := hc.2
    have hleft : cap c ≤ (earlier c hc).selected.geometry.epsilon p / 2 := by
      rw [hcapeq c hc]; exact min_le_left _ _
    have hright : cap c ≤ (earlier c hc).precision / (4 * (a - c)) := by
      rw [hcapeq c hc]; exact min_le_right _ _
    constructor
    · have hkey : 2 * cap c ≤ (earlier c hc).selected.geometry.epsilon p := by
        have h := (le_div_iff₀ (show (0 : ℝ) < 2 by norm_num)).mp hleft
        rw [mul_comm (cap c) 2] at h
        exact h
      have hmono : 2 * F.min' hFne ≤ 2 * cap c := by linarith
      exact hmono.trans hkey
    · have h4 : (0 : ℝ) < 4 * (a - c) := mul_pos (by norm_num) (sub_pos.mpr hlt)
      have hkey : 4 * (a - c) * cap c ≤ (earlier c hc).precision := by
        have h := (le_div_iff₀ h4).mp hright
        rw [mul_comm (cap c) (4 * (a - c))] at h
        exact h
      have hmono : 4 * (a - c) * F.min' hFne ≤ 4 * (a - c) * cap c :=
        mul_le_mul_of_nonneg_left hle h4.le
      exact hmono.trans hkey

end Hilbert16.PackageProofs.FiniteChildIsolation
