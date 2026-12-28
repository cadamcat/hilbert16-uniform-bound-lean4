import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorData
import Hilbert16.Blueprint.FlagCalculus.OrdinaryDerivativeTaylorGerms
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.PathSupply.Pending.JetCongr
import Hilbert16.OrdinaryPacketPackages.Passive.ProfiledValues
import Hilbert16.OrdinaryPacketPackages.Pending.ProfiledOrdinaryFamily
/-! # Differentiated Taylor comparisons for passive scalar profiles -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint Hilbert16.OneRateLayers.PathSupply Filter
open scoped Topology

/-- The selected passive coordinates are an affine profile of the same scalar.
A bound on the displacements multiplies the scalar comparison constant.
Source: 04-calculus.tex:46–77,725–729,746–784. -/
theorem ordinaryDerivativeTaylor_of_profile_germs {m d N N' M : ℕ} {ι : Type}
    {b : Space d} {room : ι → Bool → Fin m → Set ℂ}
    {scalar : ι → OrdinaryTest 1 (0 : Space 1) N}
    (scalarTaylor : OrdinaryDerivativeTaylor scalar room M)
    (ordinary : ι → OrdinaryTest d b N')
    (target : ι → Space d) (K : ℝ) (nonnegative : 0 ≤ K)
    (displacement : ∀ i, ‖target i - b‖ ≤ K)
    (value : ∀ i z, (ordinary i).value z =
      profiledOrdinaryValue b (target i) ((scalar i).value z 0))
    (reference : ∀ i sign band j (u v : ℝ), (u : ℂ) + Complex.I * v ∈ room i sign band →
      (fun x : ℝ => ((ordinary i).real_reference x j : ℂ)) =ᶠ[𝓝 u]
        fun x => (b j : ℂ) +
          ((target i j - b j : ℝ) : ℂ) • ((scalar i).real_reference x 0 : ℂ)) :
    OrdinaryDerivativeTaylor ordinary room M := by
  obtain ⟨B, hB, control⟩ := scalarTaylor
  refine ⟨K * B, mul_nonneg nonnegative hB, ?_⟩
  intro i sign band j u v inside
  let c : ℂ := ((b j : ℝ) : ℂ)
  let d : ℂ := ((target i j - b j : ℝ) : ℂ)
  let f := fun y : ℝ => (scalar i).value ((u : ℂ) + Complex.I * y) 0
  let g := fun x : ℝ => ((scalar i).real_reference x 0 : ℂ)
  have size : ‖d‖ ≤ K := by
    change ‖(((target i - b) j : ℝ) : ℂ)‖ ≤ K
    rw [Complex.norm_real]
    exact (norm_le_pi_norm _ _).trans (displacement i)
  have val : (fun y : ℝ => (ordinary i).value ((u : ℂ) + Complex.I * y) j) =
      fun y => c + d • f y := by
    funext y
    rw [value]
    simp [profiledOrdinaryValue, c, d, f, smul_eq_mul, mul_comm]
  have refJet (p : ℕ) :
      realJet p (fun x : ℝ => ((ordinary i).real_reference x j : ℂ)) u =
        realJet p (fun x => c + d • g x) u :=
    realJet_congr_nhds (reference i sign band j u v inside) p
  obtain ⟨jet, difference⟩ := control i sign band 0 u v inside
  refine ⟨?_, ?_⟩
  · intro p positive order
    rw [refJet p, profiled_realJet_affine, if_neg (by omega : p ≠ 0), zero_add]
    exact (norm_smul_le _ _).trans
      (mul_le_mul size (jet p positive order) (norm_nonneg _) nonnegative)
  · intro a p order positive pa
    have taylor : realTaylor a (fun x => c + d • g x) u =
        fun y => c + d • realTaylor a g u y :=
      funext (profiled_realTaylor_affine a g c d u)
    have refTaylor : realTaylor a (fun x : ℝ => ((ordinary i).real_reference x j : ℂ)) u =
        realTaylor a (fun x => c + d • g x) u := by
      funext y
      simp only [realTaylor, refJet]
    rw [val, refTaylor, taylor, profiled_realJet_affine, profiled_realJet_affine,
      if_neg (by omega : p ≠ 0), zero_add, zero_add, ← smul_sub]
    exact (norm_smul_le _ _).trans (by
      rw [mul_assoc]
      exact mul_le_mul size (difference a p order positive pa) (norm_nonneg _) nonnegative)

/-- Global affine value and reference identities give the same comparison
on the selected rooms. -/
theorem ordinaryDerivativeTaylor_of_profile {m d N N' M : ℕ} {ι : Type}
    {b : Space d} {room : ι → Bool → Fin m → Set ℂ}
    {scalar : ι → OrdinaryTest 1 (0 : Space 1) N}
    (scalarTaylor : OrdinaryDerivativeTaylor scalar room M)
    (ordinary : ι → OrdinaryTest d b N')
    (target : ι → Space d) (K : ℝ) (nonnegative : 0 ≤ K)
    (displacement : ∀ i, ‖target i - b‖ ≤ K)
    (value : ∀ i z, (ordinary i).value z =
      profiledOrdinaryValue b (target i) ((scalar i).value z 0))
    (reference : ∀ i u j, (ordinary i).real_reference u j =
      b j + (scalar i).real_reference u 0 * (target i j - b j)) :
    OrdinaryDerivativeTaylor ordinary room M := by
  refine ordinaryDerivativeTaylor_of_profile_germs scalarTaylor ordinary target K nonnegative
    displacement value ?_
  intro i sign band j u v inside
  exact Filter.Eventually.of_forall fun x => by
    simp [reference, smul_eq_mul, mul_comm]

#print axioms ordinaryDerivativeTaylor_of_profile_germs
#print axioms ordinaryDerivativeTaylor_of_profile

end Hilbert16.OrdinaryPacketPackages
