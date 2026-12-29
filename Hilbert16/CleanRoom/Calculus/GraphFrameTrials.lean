import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.TrialAccess
import Hilbert16.CleanRoom.Calculus.StripFamily
import Hilbert16.CleanRoom.Calculus.RealBackstep
/-! # Trials of the old chart along a family of the solved chart

A family of the solved chart takes its reference backgrounds from the old backgrounds on the real
branch. A strip test which keeps the lower real jets of the ordinary input and of the branch
therefore has the reference jets of the old backgrounds at its point. Such tests are trials of the
old chart over the given family.
Source: `04-calculus.tex:46–77,223–241,663–709,795–855,927–939`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ContDiff Topology

open private composition_jet from Hilbert16.CleanRoom.Calculus.CompositeJets

/-- Two curves with the same coordinate jets have the same jets after a smooth map. -/
theorem realJet_comp_eq {p : ℕ} {f f' : ℝ → Space p} {g : Space p → ℂ} {t : ℝ} {r : ℕ}
    (smooth : ContDiffAt ℝ r f t) (smooth' : ContDiffAt ℝ r f' t) (outer : ContDiffAt ℝ r g (f t))
    (jets : ∀ a ≤ r, ∀ j, realJet a (fun x => (f x j : ℂ)) t = realJet a (fun x => (f' x j : ℂ)) t) :
    ∀ a ≤ r, realJet a (fun x => g (f x)) t = realJet a (fun x => g (f' x)) t := by
  refine composition_jet smooth smooth' outer fun a ha => ?_
  have ord : (a : ℕ∞ω) ≤ r := by exact_mod_cast ha
  apply ContinuousMultilinearMap.ext
  intro v
  simp only [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  congr 1
  funext j
  let L : Space p →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
  have observe : iteratedDeriv a (L ∘ f) t = iteratedDeriv a (L ∘ f') t := by
    change iteratedDeriv a (fun x => (f x j : ℂ)) t = iteratedDeriv a (fun x => (f' x j : ℂ)) t
    simpa only [iteratedDeriv_eq_iterate, realJet] using jets a ha j
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left smooth ord, L.iteratedFDeriv_comp_left smooth' ord] at observe
  exact Complex.ofReal_injective observe

/-- The real reference of a strip test is smooth.
Source: `04-calculus.tex:46–57`. -/
theorem StripTests.reference_contDiffAt {n : ℕ} {b : Space n} {ι : Type} (O : StripTests n b ι) (i : ι)
    (r : ℕ) (t : ℝ) : ContDiffAt ℝ r (O.reference i) t := by
  refine contDiffAt_pi.mpr fun j => ?_
  have h := (O.reference_smooth i j).contDiffAt (x := t)
  have read : (fun v : ℝ => O.reference i v j) = fun v : ℝ => ((O.reference i v j : ℂ)).re := rfl
  rw [read]
  exact (Complex.reCLM.contDiff.contDiffAt.comp t h).of_le (by exact_mod_cast le_top)

variable {Tag : Type} {m n k q : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {P : OrdinaryImplicitProblem Tag F n q b u} {S : RealSquarePacketSystem P}
  {R : PacketRealImplicitRoom S}

/-- The composite reference over the free path is the input of the old chart on the real branch.
Source: `04-calculus.tex:831–855`. -/
theorem freePathInput_composite {W : PacketRequest m n k b} (T : PacketTest F n b W)
    (branch : Space (n + k) → Space q) (t : ℝ) :
    freePathInput T.path (compositeOldReference T branch) t =
      realOrdinaryGraphInput (packetRealSourcePath T t) (branch (packetRealSourcePath T t)) := by
  funext j
  refine Fin.addCases (fun l => ?_) (fun l => ?_) j
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) l <;>
      simp only [freePathInput, compositeOldReference, realOrdinaryGraphInput, packetOrdinaryInput,
        packetRealSourcePath, Fin.append_left, Fin.append_right]
  · simp only [freePathInput, realOrdinaryGraphInput, packetFreeInput, packetRealSourcePath,
      Fin.append_right]

end Hilbert16.CleanRoom
