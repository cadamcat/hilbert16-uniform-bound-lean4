import Mathlib.Algebra.Order.ToIntervalMod
import Hilbert16.BoundaryPassages.Jordan
import Hilbert16.Challenge
/-! # Isolation of a local arc in a simple periodic curve -/

noncomputable section

namespace Hilbert16.BoundaryPassages

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Simplicity on one half-open period implies simplicity on every translated period. -/
theorem periodic_injOn_period {z : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hp : Function.Periodic z T) (hi : Set.InjOn z (Ico 0 T)) (a : ℝ) :
    Set.InjOn z (Ico a (a + T)) := by
  intro x hx y hy hxy
  let n := toIcoDiv hT 0 x
  let m := toIcoDiv hT 0 y
  have hxn : x - n • T ∈ Ico 0 T := by
    simpa only [zero_add] using sub_toIcoDiv_zsmul_mem_Ico hT 0 x
  have hym : y - m • T ∈ Ico 0 T := by
    simpa only [zero_add] using sub_toIcoDiv_zsmul_mem_Ico hT 0 y
  have heq : x - n • T = y - m • T :=
    hi hxn hym ((hp.sub_zsmul_eq n).trans (hxy.trans (hp.sub_zsmul_eq m).symm))
  have hrep : x = y + (n - m) • T := by
    simp only [sub_smul, zsmul_eq_mul] at heq ⊢
    linarith
  have hnm : n - m = 0 :=
    (existsUnique_add_zsmul_mem_Ico hT y a).unique (hrep ▸ hx) (by simpa using hy)
  simpa only [hnm, zero_smul, add_zero] using hrep

/-- The image near an interior parameter value cannot contain a remote part of a simple period. -/
theorem periodic_local_image {z : ℝ → Plane} {T : ℝ} (hT : 0 < T)
    (hz : Continuous z) (hp : Function.Periodic z T) (hi : Set.InjOn z (Ico 0 T))
    (s : ℝ) {J : Set ℝ} (hJ : IsOpen J) (hs : s ∈ J) :
    ∀ᶠ w in 𝓝 (z s), w ∈ range z → w ∈ z '' J := by
  let a := s - T / 2
  have hsa : a < s := by dsimp [a]; linarith
  have has : s < a + T := by dsimp [a]; linarith
  have hinj := periodic_injOn_period hT hp hi a
  have hfiber : ∀ u ∈ Icc a (a + T), z u = z s → u = s := by
    intro u hu heq
    rcases hu.2.lt_or_eq with hlt | hend
    · exact hinj ⟨hu.1, hlt⟩ ⟨hsa.le, has⟩ heq
    · have hza : z a = z s := by rw [hend, hp a] at heq; exact heq
      have he := hinj ⟨le_rfl, by linarith⟩ ⟨hsa.le, has⟩ hza
      exact (hsa.ne he).elim
  let K := Icc a (a + T) \ J
  have hK : IsCompact K := isCompact_Icc.diff hJ
  have hclosed : IsClosed (z '' K) := (hK.image hz).isClosed
  have hnot : z s ∉ z '' K := by
    rintro ⟨u, hu, heq⟩
    exact hu.2 ((hfiber u hu.1 heq) ▸ hs)
  filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with w hw hwr
  have hrepr : w ∈ z '' Icc a (a + T) := by rw [hp.image_Icc hT a]; exact hwr
  obtain ⟨u, hu, rfl⟩ := hrepr
  refine ⟨u, ?_, rfl⟩
  by_contra hnu
  exact hw ⟨u, ⟨hu, hnu⟩, rfl⟩

#print axioms periodic_injOn_period
#print axioms periodic_local_image

end Hilbert16.BoundaryPassages
