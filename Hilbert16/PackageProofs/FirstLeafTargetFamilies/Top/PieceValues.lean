import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FirstLeafTargetFamilies.Top.TransitionIdentity
/-!
# Actual probe values on all terminal inner pieces

On each retained inner piece, the coupled formula carries the previously
selected exponents. The last scale is a free coordinate, so its terminal
factor completes the remaining normalization at that piece's own background.
Source: 03-separation.tex:237–244,1118–1147,1288–1299.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FirstLeafTargetFamilies

open Hilbert16.Blueprint Set
open scoped BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

private theorem sum_atoms (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ ∃ g ∈ f :: fs, a ∈ g.atoms
    simp [ih]

private theorem sum_eval (fs : List (PacketFormula C))
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map (fun f => f.eval v x)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change f.eval v x + (PacketFormula.sum fs).eval v x =
      f.eval v x + (fs.map (fun g => g.eval v x)).sum
    rw [ih]

private theorem atom_value (E : PacketEvaluation C T) (a : PacketAtom C)
    (z : ℂ) (hz : z ∈ a.domain E) (W : Set (ComplexSpace (n + k)))
    (hx : T.input z ∈ W) (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (actual : ∃ r : a.function.Representative,
      a.function.tag r = (a.evaluation E).lift ∧ W ⊆ a.function.domain r ∧
        EqOn (v a) (a.function.value r) W) :
    v a (T.input z) = (a.evaluation E).jet [] z := by
  obtain ⟨r, hr, hdom, hv⟩ := actual
  obtain ⟨s, hs⟩ := leaf_sample_representative (a.evaluation E) hz
  exact (hv hx).trans
    ((a.function.overlap r s.representative (hr.trans s.same_lift.symm)
      ⟨hdom hx, s.contains⟩).trans (hs []).symm)

/-- A coupled piece evaluates its literal raw prefix and all its selected
later factors at the same original band background. -/
theorem leaf_coupled_piece_zeroth (E : PacketEvaluation C T)
    (sign : Bool) (j p : Fin m) (ell : Space m)
    (U : Set ℂ) (V : FormulaEvaluation E (coupledFormula sign j p ell) U)
    (z : ℂ) (hz : z ∈ U) (hroom : z ∈ (T.geometry.room sign j).domain) :
    V.jet [] z =
      (E.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
        Complex.exp (∑ l, ((if j ≤ l ∧ l < p then ell l else 0 : ℝ) : ℂ) *
          (T.geometry.determination sign j).scale l z) := by
  classical
  obtain ⟨W, v, _, hx, hatoms, _, hjets⟩ := V.local_formula z hz
  have hvalue := fun a ha => atom_value E a z (V.atom_domains a ha hz) W hx v (hatoms a ha)
  have hraw := hvalue (.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩) (by
    simp [coupledFormula, PacketFormula.atoms])
  have hlogs : ∀ l, v (.logarithm sign j l) (T.input z) =
      (T.geometry.determination sign j).logarithm l z := by
    intro l
    have hl := hvalue (.logarithm sign j l) (by
      simp only [coupledFormula, PacketFormula.normalization, PacketFormula.atoms,
        List.mem_append, List.mem_singleton, sum_atoms, List.mem_ofFn]
      exact Or.inr ⟨_, ⟨l, rfl⟩, by simp [PacketFormula.atoms]⟩)
    exact hl.trans (E.logarithm_identity sign j l z hroom)
  rw [hjets []]
  dsimp only [complexIndependentJet]
  simp only [coupledFormula, PacketFormula.normalization, PacketFormula.eval,
    sum_eval, List.map_ofFn, List.sum_ofFn]
  rw [hraw]
  congr 1
  apply congrArg Complex.exp
  apply Finset.sum_congr rfl
  intro l _
  simp only [Function.comp_apply, PacketFormula.eval]
  rw [hlogs l]
  rfl


end Hilbert16.PackageProofs.FirstLeafTargetFamilies
