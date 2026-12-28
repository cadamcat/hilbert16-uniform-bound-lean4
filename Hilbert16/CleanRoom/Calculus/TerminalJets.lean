import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CutoffLosses
import Hilbert16.CleanRoom.Calculus.FormulaGerms
import Hilbert16.CleanRoom.Calculus.RawTerminal
import Hilbert16.CleanRoom.Calculus.SolvedReads
import Hilbert16.Retest.FormalArray
/-! # Terminal coefficients are bounded on a fitting ordinary room

The derivatives of a terminal coefficient in the independent inputs are smooth functions of the ordinary coordinates on its
domain. When the closure of the ordinary room of a request lies in the domains of its terminal coefficients, these derivatives
are bounded there, by one constant for all families.
Source: `03-separation.tex:91–98`; `04-calculus.tex:46–77,95–109,407–415`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.ScaleLoss

open Filter Set Hilbert16.Blueprint Hilbert16.CleanRoom.Series
open scoped Topology

/-- The derivatives of a function of the ordinary coordinates are smooth functions of these coordinates.
Source: `04-calculus.tex:95–109`. -/
theorem ordinary_jets {n k : ℕ} {f : ComplexSpace n → ℂ} {D : Set (ComplexSpace n)} (openD : IsOpen D) (hf : AnalyticOnNhd ℂ f D)
    (w : List (ComplexDerivativeSlot (n + k))) : ∃ g : ComplexSpace n → ℂ, ContDiffOn ℝ (⊤ : ℕ∞) g D ∧
      ∀ x : ComplexSpace (n + k), ordinaryPart n k x ∈ D →
        complexIndependentJet w (fun y => f (ordinaryPart n k y)) x = g (ordinaryPart n k x) := by
  let π : ComplexSpace (n + k) →L[ℝ] ComplexSpace n := (ordinaryPart n k).restrictScalars ℝ
  induction w with
  | nil =>
    refine ⟨f, fun y hy => ?_, fun x _ => rfl⟩
    exact ((hf y hy).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  | cons s w ih =>
    obtain ⟨g, smooth, same⟩ := ih
    refine ⟨fun y => fderiv ℝ g y (π (Pi.single s.1 (if s.2 then Complex.I else 1))), ?_, fun x hx => ?_⟩
    · exact (smooth.fderiv_of_isOpen openD (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffOn_const
    · have near : complexIndependentJet w (fun y => f (ordinaryPart n k y)) =ᶠ[𝓝 x] g ∘ π := by
        filter_upwards [π.continuous.continuousAt.preimage_mem_nhds (openD.mem_nhds hx)] with y hy
        exact same y hy
      have diff : DifferentiableAt ℝ g (π x) := (smooth.contDiffAt (openD.mem_nhds hx)).differentiableAt (by simp)
      change fderiv ℝ (complexIndependentJet w fun y => f (ordinaryPart n k y)) x (Pi.single s.1 (if s.2 then Complex.I else 1)) = _
      rw [near.fderiv_eq, (diff.hasFDerivAt.comp x π.hasFDerivAt).fderiv]
      rfl

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- One coefficient on a compact set in its domain. -/
theorem exists_leaf_bound (K : PacketCore Tag F n b) (sign : Bool) (ν : Space m) {Z : Set (ComplexSpace n)} (compact : IsCompact Z)
    (inside : Z ⊆ (K.coefficient sign ν).domain) (words : Finset (List (ComplexDerivativeSlot (n + k)))) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (D : Set ℂ) (input : ℂ → ComplexSpace (n + k)) (V : LiftedEvaluation (K.raw sign (PacketLabel.leaf m ν)) D input) (z : ℂ),
      z ∈ D → (fun j => input z (Fin.castAdd k j)) ∈ Z → ∀ w ∈ words, ‖V.jet w z‖ ≤ M := by
  classical
  have dom := (K.coefficient sign ν).domain_open
  choose g smooth same using fun w => ordinary_jets (k := k) dom (K.coefficient sign ν).analytic w
  choose M hM using fun w => compact.exists_bound_of_continuousOn ((smooth w).continuousOn.mono inside)
  refine ⟨∑ w ∈ words, |M w|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun D input V z hz here w hw => ?_⟩
  obtain ⟨U, r, _, zU, _, read⟩ := V.locally_represented z hz
  obtain ⟨at', jets⟩ := read z ⟨zU, hz⟩
  have here' : ordinaryPart n k (input z) ∈ (K.coefficient sign ν).domain := inside here
  have near : (K.raw sign (PacketLabel.leaf m ν)).value r =ᶠ[𝓝 (input z)] fun y => (K.coefficient sign ν).value (ordinaryPart n k y) := by
    filter_upwards [((K.raw sign (PacketLabel.leaf m ν)).domain_open r).mem_nhds at',
      (ordinaryPart n k).continuous.continuousAt.preimage_mem_nhds (dom.mem_nhds here')] with y h1 h2
    exact K.terminal_identity sign ν r y h1 h2
  rw [jets w, (jet_germ w near).eq_of_nhds, same w _ here']
  exact ((hM w _ here).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun w => |M w|) (fun _ _ => abs_nonneg _) hw)

/-- The requested terminal coefficients are bounded in all families of a request whose ordinary room fits them.
Source: `03-separation.tex:91–98`; `04-calculus.tex:95–109,407–415`. -/
theorem exists_terminal_bound (K : PacketCore Tag F n b) (W : PacketRequest m n k b) (Y : Finset (Bool × PacketLabel m))
    (labels : ∀ sign α, W.RequestedMainLabel sign α → (sign, α) ∈ Y)
    (fits : ∀ sign (ν : Space m), (sign, PacketLabel.leaf m ν) ∈ Y → closure W.ordinary.larger ⊆ (K.coefficient sign ν).domain) :
    ∃ M : ℝ, ∀ {ι : Type} {A : ControlledPacketTests F b W ι} (E : ∀ i, PacketEvaluation K (A.test i)), TerminalBounded E M := by
  classical
  have each (y : Bool × PacketLabel m) : ∃ M : ℝ, 0 ≤ M ∧ ∀ ν, y.2 = PacketLabel.leaf m ν → y ∈ Y →
      ∀ (D : Set ℂ) (input : ℂ → ComplexSpace (n + k)) (V : LiftedEvaluation (K.raw y.1 y.2) D input) (z : ℂ),
        z ∈ D → (fun j => input z (Fin.castAdd k j)) ∈ closure W.ordinary.larger → ∀ w ∈ W.derivatives, ‖V.jet w z‖ ≤ M := by
    obtain ⟨sign, α⟩ := y
    by_cases h : (∃ ν, α = PacketLabel.leaf m ν) ∧ (sign, α) ∈ Y
    · obtain ⟨⟨ν, rfl⟩, hY⟩ := h
      obtain ⟨M, M0, bound⟩ := exists_leaf_bound K sign ν W.ordinary.larger_compact_closure (fits sign ν hY) W.derivatives
      exact ⟨M, M0, fun _ _ _ => bound⟩
    · exact ⟨0, le_rfl, fun ν e hY => (h ⟨⟨ν, e⟩, hY⟩).elim⟩
  choose M M0 bound using each
  refine ⟨∑ y ∈ Y, M y, fun {ι A} E i sign α top asked sign' j' z room here w hw => ?_⟩
  have hY := labels sign α asked
  obtain ⟨ν, e⟩ : ∃ ν, α = PacketLabel.leaf m ν := by
    obtain ⟨p, β⟩ := α
    obtain rfl : p = Fin.last m := Fin.ext top
    exact ⟨β, rfl⟩
  have ordinary : (fun j => (A.test i).input z (Fin.castAdd k j)) = (A.test i).ordinary.value z :=
    funext fun j => Fin.append_left _ _ _
  refine (bound (sign, α) ν e hY _ _ ((E i).raw sign α) z here ?_ w hw).trans
    (Finset.single_le_sum (f := M) (fun y _ => M0 y) hY)
  rw [ordinary]
  exact subset_closure ((A.test i).room_ordinary_range room).2

#print axioms ordinary_jets
#print axioms exists_terminal_bound

end Hilbert16.CleanRoom.ScaleLoss
