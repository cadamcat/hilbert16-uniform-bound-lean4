import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Profile.ScalarControls
/-! # Higher slow jets of a retained scalar -/

noncomputable section
namespace Hilbert16.OrdinaryPacketPackages

open Filter Hilbert16.Blueprint
open scoped Topology

/- Choose the controls at order a. On the eventual real ray u>scalar.start,
forward_domain and positive halfWidth give domain membership. Positive
jets are squeezed by smallJets.value tending to zero. Fin 1 has one
coordinate, so the same estimate supplies any j. No analyticity bound is
inferred and no common return time over members is asserted. -/
theorem scalarForwardRealControls_slow_jets {ι : Type} {N : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N)
    {forward : ι → ℝ} (controls : ScalarForwardRealControls scalar forward) :
    ∀ i (j : Fin 1) (a : ℕ), 0 < a →
      Tendsto (realJet a (fun u => ((scalar i).real_reference u j : ℂ)))
        atTop (nhds 0) := by
  intro i j a ha
  have hj : j = 0 := Fin.fin_one_eq_zero j
  subst hj
  let data := (controls a).some
  refine squeeze_zero_norm' ?_ data.smallJets.tends_zero
  filter_upwards [eventually_gt_atTop (scalar i).start, eventually_ge_atTop (forward i)] with u hu hf
  exact data.positive_jet_small i a ha (le_refl a) u
    ((scalar i).forward_domain (u : ℂ) (by simpa using hu)
      (by simpa using (scalar i).halfWidth_positive)) hf

/-- Stored finite controls give every later positive real-jet limit.
Source: 04-calculus.tex:34–42,54–57,67–77,780–784. -/
theorem scalarFullRealControls_slow_jets {ι : Type} {N : ℕ}
    (scalar : ι → OrdinaryTest 1 (0 : Space 1) N)
    (controls : ScalarFullRealControls scalar) :
    ∀ i (j : Fin 1) (a : ℕ), 0 < a →
      Tendsto (realJet a (fun u => ((scalar i).real_reference u j : ℂ)))
        atTop (nhds 0) := by
  intro i j a ha
  have hj : j = 0 := Fin.fin_one_eq_zero j
  subst hj
  let data := (controls a).some
  refine squeeze_zero_norm' ?_ data.smallJets.tends_zero
  refine (eventually_gt_atTop (scalar i).start).mono fun u hu => ?_
  exact data.positive_jet_small i a ha (le_refl a) u
    ((scalar i).forward_domain (u : ℂ) (by simpa using hu)
      (by simpa using (scalar i).halfWidth_positive))

end Hilbert16.OrdinaryPacketPackages
