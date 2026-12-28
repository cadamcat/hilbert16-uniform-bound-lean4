import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.TargetFamiliesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
/-!
# Compact extraction of real ordinary targets

Real points in a compact complex set have a subsequence converging to a real point of the set.
Source: 03-separation.tex:1128–1147,1288–1299.
-/

noncomputable section

namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}


/-- A subsequence of real points in a compact set converges to a real point of the set.
Source: 03-separation.tex:1128–1147,1288–1299. -/
theorem exists_convergent_real_subsequence (x : ℕ → Space n) (Kc : Set (ComplexSpace n))
    (hKc : IsCompact Kc) (hx : ∀ q, (fun j => (x q j : ℂ)) ∈ Kc) :
    ∃ (σ : ℕ → ℕ) (t : Space n), StrictMono σ ∧ (fun j => (t j : ℂ)) ∈ Kc ∧
      Tendsto (fun q => fun j => (x (σ q) j : ℂ)) atTop (𝓝 (fun j => (t j : ℂ))) := by
  obtain ⟨y, hyKc, σ, hσ, hconv⟩ := hKc.tendsto_subseq hx
  have him : ∀ j : Fin n, (y j).im = 0 := by
    intro j
    have htend : Tendsto (fun q => ((x (σ q) j : ℂ)).im) atTop (𝓝 (y j).im) :=
      (Complex.continuous_im.tendsto (y j)).comp (tendsto_pi_nhds.mp hconv j)
    have heq : (fun q => ((x (σ q) j : ℂ)).im) = (fun _ => (0 : ℝ)) := by
      ext q
      exact Complex.ofReal_im (x (σ q) j)
    rw [heq] at htend
    exact tendsto_nhds_unique htend tendsto_const_nhds
  let t : Space n := fun j => (y j).re
  have hyt : (fun j => (t j : ℂ)) = y := by
    ext j
    apply Complex.ext
    · simp only [Complex.ofReal_re, t]
    · simp only [Complex.ofReal_im, t]
      exact (him j).symm
  refine ⟨σ, t, hσ, ?_, ?_⟩
  · rw [hyt]
    exact hyKc
  · rw [hyt]
    exact hconv

end Hilbert16.PackageProofs.FirstLeafTargetFamilies
