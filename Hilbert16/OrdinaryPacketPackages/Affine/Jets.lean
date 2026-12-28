import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.PackageProofs.HolomorphicProxies.Top.FirstBandAnalytic
import Hilbert16.PacketCalculus.LiftedDerivatives
/-!
# Independent jets after an affine change of ordinary inputs

The affine change of independent inputs has a complex-linear part with a real
matrix on the ordinary block and the identity on the free block. A derivative
in a real or imaginary ordinary direction of a pulled-back function is the
same kind of derivative of the old function along the image direction, so a
jet along a word is a fixed real combination of old jets along words of the
same length, the same real/imaginary pattern and the same free letters.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Set Filter
open scoped Topology
open Hilbert16.Blueprint

variable {n k : ℕ}

/-- The complex-linear part of the affine change of independent inputs. -/
abbrev affineInputLinear (k : ℕ) (L : Space n ≃L[ℝ] Space n) :
    ComplexSpace (n + k) →L[ℂ] ComplexSpace (n + k) :=
  ordinaryBlockLinear k (complexOrdinaryLinear L.toContinuousLinearMap)

theorem complexAffinePacketInput_eq (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (z : ComplexSpace (n + k)) :
    complexAffinePacketInput k b c L z =
      Fin.append (fun i => ((b - L c) i : ℂ)) 0 + affineInputLinear k L z :=
  rfl

/-- The real basis direction of a derivative slot. -/
def slotDir (s : ComplexDerivativeSlot (n + k)) : ComplexSpace (n + k) :=
  Pi.single s.1 (if s.2 then Complex.I else 1)

/-- The coefficient of the direction of `s'` in the image of the direction of
`s`: the matrix of `L` on ordinary slots of the same kind, the identity on free
slots. -/
def slotCoeff (L : Space n ≃L[ℝ] Space n) (s s' : ComplexDerivativeSlot (n + k)) : ℝ :=
  if s.2 = s'.2 then
    Fin.addCases (motive := fun _ => ℝ)
      (fun i => Fin.addCases (motive := fun _ => ℝ)
        (fun i' => L (Pi.single i 1) i') (fun _ => 0) s'.1)
      (fun j => Fin.addCases (motive := fun _ => ℝ)
        (fun _ => 0) (fun j' => if j = j' then 1 else 0) s'.1) s.1
  else 0

theorem sum_smul_slotDir_apply (f : ComplexDerivativeSlot (n + k) → ℝ) (t : Fin (n + k)) :
    (∑ s', f s' • slotDir s') t = ∑ ι : Bool, f (t, ι) • (if ι then Complex.I else 1) := by
  rw [Finset.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single t]
  · refine Finset.sum_congr rfl fun ι _ => ?_
    simp [slotDir]
  · intro a _ hat
    refine Finset.sum_eq_zero fun ι _ => ?_
    simp [slotDir, Pi.single_apply, Ne.symm hat]
  · intro h
    exact absurd (Finset.mem_univ t) h

theorem castAdd_ne_natAdd (i : Fin n) (j : Fin k) :
    (Fin.castAdd k i : Fin (n + k)) ≠ Fin.natAdd n j := by
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem natAdd_ne_natAdd {j j' : Fin k} (h : j ≠ j') :
    (Fin.natAdd n j : Fin (n + k)) ≠ Fin.natAdd n j' := by
  intro e
  apply h
  have := congrArg Fin.val e
  simp only [Fin.val_natAdd] at this
  exact Fin.ext (by omega)

theorem slotCoeff_flip (L : Space n ≃L[ℝ] Space n) (s : ComplexDerivativeSlot (n + k))
    (t : Fin (n + k)) : slotCoeff L s (t, !s.2) = 0 := by
  simp [slotCoeff]

theorem affineInputLinear_slotDir (L : Space n ≃L[ℝ] Space n)
    (s : ComplexDerivativeSlot (n + k)) :
    affineInputLinear k L (slotDir s) = ∑ s', slotCoeff L s s' • slotDir s' := by
  obtain ⟨j, ι⟩ := s
  funext t
  rw [sum_smul_slotDir_apply]
  have hpair : ∀ g : Bool → ℂ, ∑ ι' : Bool, g ι' = g ι + g (!ι) := by
    intro g
    cases ι <;> simp [add_comm]
  rw [hpair, slotCoeff_flip (s := (j, ι)), zero_smul, add_zero]
  refine Fin.addCases (fun i'' => ?_) (fun j'' => ?_) t
  · rw [ordinaryBlockLinear_left, complexOrdinaryLinear_apply]
    refine Fin.addCases (fun i => ?_) (fun j0 => ?_) j
    · rw [Finset.sum_eq_single i]
      · simp [slotDir, slotCoeff, Complex.real_smul, mul_comm]
      · intro b _ hb
        simp [slotDir, Pi.single_apply, hb]
      · intro h
        exact absurd (Finset.mem_univ i) h
    · rw [Finset.sum_eq_zero]
      · simp [slotCoeff]
      · intro b _
        simp [slotDir, Pi.single_apply, castAdd_ne_natAdd]
  · rw [ordinaryBlockLinear_right]
    refine Fin.addCases (fun i => ?_) (fun j0 => ?_) j
    · simp [slotDir, slotCoeff, Pi.single_apply, (castAdd_ne_natAdd i j'').symm]
    · by_cases h : j0 = j''
      · subst h
        simp [slotDir, slotCoeff]
      · have h' : (Fin.natAdd n j'' : Fin (n + k)) ≠ Fin.natAdd n j0 :=
          natAdd_ne_natAdd (Ne.symm h)
        simp [slotDir, slotCoeff, Pi.single_apply, h, h']

/-- The coefficient of an old word in the expansion of a new word. -/
def wordCoeff (L : Space n ≃L[ℝ] Space n) :
    List (ComplexDerivativeSlot (n + k)) → List (ComplexDerivativeSlot (n + k)) → ℝ
  | [], [] => 1
  | s :: w, s' :: v => slotCoeff L s s' * wordCoeff L w v
  | _, _ => 0

/-- Sums over tuples of length `m + 1` split off the first entry. -/
theorem sum_fin_succ_pi {α : Type} [Fintype α] [DecidableEq α] {m : ℕ} (f : (Fin (m + 1) → α) → ℂ) :
    ∑ σ : Fin (m + 1) → α, f σ = ∑ a : α, ∑ τ : Fin m → α, f (Fin.cons a τ) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => α).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The affine input has derivative its complex-linear part at every point. -/
theorem hasFDerivAt_complexAffinePacketInput (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    (y : ComplexSpace (n + k)) :
    HasFDerivAt (complexAffinePacketInput k b c L)
      ((affineInputLinear k L).restrictScalars ℝ) y := by
  have h := ((affineInputLinear k L).restrictScalars ℝ).hasFDerivAt (x := y)
  have h' := h.const_add (Fin.append (fun i => ((b - L c) i : ℂ)) 0)
  exact h'

/-- The jet of a pulled-back smooth function along a word, expanded in old jets. -/
theorem complexIndependentJet_affine (b c : Space n) (L : Space n ≃L[ℝ] Space n)
    {g : ComplexSpace (n + k) → ℂ} {U : Set (ComplexSpace (n + k))} (hU : IsOpen U)
    (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
    ∀ (w : List (ComplexDerivativeSlot (n + k))) (y : ComplexSpace (n + k)),
      complexAffinePacketInput k b c L y ∈ U →
      complexIndependentJet w (g ∘ complexAffinePacketInput k b c L) y =
        ∑ σ : Fin w.length → ComplexDerivativeSlot (n + k),
          (wordCoeff L w (List.ofFn σ) : ℂ) *
            complexIndependentJet (List.ofFn σ) g (complexAffinePacketInput k b c L y) := by
  intro w
  induction w with
  | nil =>
    intro y _
    simp [complexIndependentJet, wordCoeff]
  | cons s w ih =>
    intro y hy
    set A := complexAffinePacketInput k b c L with hAdef
    have hV : IsOpen (A ⁻¹' U) := hU.preimage (complexAffinePacketInput_continuous b c L)
    have hev : complexIndependentJet w (g ∘ A) =ᶠ[𝓝 y] fun y' =>
        ∑ σ : Fin w.length → ComplexDerivativeSlot (n + k),
          (wordCoeff L w (List.ofFn σ) : ℂ) *
            complexIndependentJet (List.ofFn σ) g (A y') := by
      filter_upwards [hV.mem_nhds hy] with y' hy' using ih y' hy'
    -- derivatives of the old jets at the image point
    have hjet : ∀ v : List (ComplexDerivativeSlot (n + k)),
        HasFDerivAt (fun y' => complexIndependentJet v g (A y'))
          ((fderiv ℝ (complexIndependentJet v g) (A y)).comp
            ((affineInputLinear k L).restrictScalars ℝ)) y := by
      intro v
      have hd : DifferentiableAt ℝ (complexIndependentJet v g) (A y) :=
        ((Hilbert16.PacketCalculus.independentJet_smooth hU hg v).contDiffAt (hU.mem_nhds hy)).differentiableAt
          (by simp)
      exact hd.hasFDerivAt.comp y (hasFDerivAt_complexAffinePacketInput b c L y)
    have hsum : HasFDerivAt (fun y' => ∑ σ : Fin w.length → ComplexDerivativeSlot (n + k),
          (wordCoeff L w (List.ofFn σ) : ℂ) *
            complexIndependentJet (List.ofFn σ) g (A y'))
        (∑ σ : Fin w.length → ComplexDerivativeSlot (n + k),
          (wordCoeff L w (List.ofFn σ) : ℂ) •
            ((fderiv ℝ (complexIndependentJet (List.ofFn σ) g) (A y)).comp
              ((affineInputLinear k L).restrictScalars ℝ))) y := by
      apply HasFDerivAt.fun_sum
      intro σ _
      exact (hjet (List.ofFn σ)).const_mul _
    obtain ⟨j, ι⟩ := s
    change fderiv ℝ (complexIndependentJet w (g ∘ A)) y
        (Pi.single j (if ι then Complex.I else 1)) = _
    rw [hev.fderiv_eq, hsum.fderiv]
    change _ = ∑ σ : Fin (w.length + 1) → ComplexDerivativeSlot (n + k), _
    rw [sum_fin_succ_pi]
    simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars']
    have hdir : affineInputLinear k L (Pi.single j (if ι then Complex.I else 1)) =
        ∑ s', slotCoeff L (j, ι) s' • slotDir s' :=
      affineInputLinear_slotDir L (j, ι)
    simp only [hdir, map_sum, map_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun τ _ => ?_
    obtain ⟨ja, ιa⟩ := a
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, wordCoeff, slotDir,
      complexIndependentJet, Complex.real_smul, smul_eq_mul]
    push_cast
    ring

end Hilbert16.OrdinaryPacketPackages
