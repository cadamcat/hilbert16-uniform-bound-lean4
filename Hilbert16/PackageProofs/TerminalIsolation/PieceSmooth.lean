import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.TerminalIsolation.PieceEvaluation
import Hilbert16.RootTargets.RootPacket
import Hilbert16.Separation.RateDefects
/-!
# Regularity of actual coupled band pieces

Local representatives of the requested raw functions and logarithms are
smooth. The coupled formula uses their field operations and exponentials;
its empty jet is continuously differentiable on the whole band room.
Source: 03-separation.tex:270–294; 04-calculus.tex:101–109.
-/

noncomputable section

namespace Hilbert16.PackageProofs.TerminalIsolation

open Hilbert16.Blueprint Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {T : PacketTest F n b R}

/-- The packet input is real continuously differentiable wherever its
ordinary and free coordinates are defined. -/
theorem packetInput_contDiffAt {z : ℂ}
    (hord : z ∈ T.ordinary.domain) (hpath : z ∈ T.path.domain) :
    ContDiffAt ℝ 1 T.input z :=
  ((Hilbert16.RootTargets.packetInput_analytic hord hpath).restrictScalars (𝕜 := ℝ)).contDiffAt

/-- No coordinate functions and no inner independent derivatives: the formula
evaluates through the field operations and exponentials alone. -/
def SmoothPiece : PacketFormula C → Prop
  | .constant _ => True
  | .coordinate _ => False
  | .atom _ => True
  | .add f g => SmoothPiece f ∧ SmoothPiece g
  | .mul f g => SmoothPiece f ∧ SmoothPiece g
  | .inv f => SmoothPiece f
  | .exp f => SmoothPiece f
  | .differentiate _ _ => False

theorem smoothPiece_sum {l : List (PacketFormula C)}
    (h : ∀ f ∈ l, SmoothPiece f) : SmoothPiece (PacketFormula.sum l) := by
  induction l with
  | nil => exact trivial
  | cons f l ih =>
      exact ⟨h f (by simp), ih fun g hg => h g (by simp [hg])⟩

theorem smoothPiece_normalization (sign : Bool) (j : Fin m) (ν : Space m) :
    SmoothPiece (PacketFormula.normalization (C := C) sign j ν) := by
  have hsum : SmoothPiece (PacketFormula.sum (C := C) (List.ofFn (fun i : Fin m =>
      PacketFormula.mul (C := C) (.constant ((ν i : ℂ)))
        (.exp (.atom (PacketAtom.logarithm (C := C) sign j i)))))) := by
    refine smoothPiece_sum ?_
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact ⟨trivial, trivial⟩
  exact hsum

/-- A coupled formula evaluates through field operations and exponentials. -/
theorem smoothPiece_coupledFormula (sign : Bool) (j p : Fin m) (ell : Space m) :
    SmoothPiece (coupledFormula (C := C) sign j p ell) :=
  ⟨trivial, smoothPiece_normalization sign j (fun i => if j ≤ i ∧ i < p then ell i else 0)⟩

/-- A smooth-piece formula of `C^1` atoms is `C^1` where it is regular. -/
theorem smoothPiece_contDiffOn (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    {W : Set (ComplexSpace (n + k))} (f : PacketFormula C) (hf : SmoothPiece f)
    (hv : ∀ a ∈ f.atoms, ContDiffOn ℝ 1 (v a) W)
    (hreg : ∀ x ∈ W, f.RegularAt v x) :
    ContDiffOn ℝ 1 (f.eval v) W := by
  induction f with
  | constant c => exact contDiffOn_const
  | coordinate j => exact (hf : False).elim
  | atom a => exact hv a (by simp [PacketFormula.atoms])
  | add f g hf' hg' =>
      exact (hf' hf.1 (fun a ha => hv a (List.mem_append_left _ ha))
        (fun x hx => (hreg x hx).1)).add
        (hg' hf.2 (fun a ha => hv a (List.mem_append_right _ ha))
          (fun x hx => (hreg x hx).2))
  | mul f g hf' hg' =>
      exact (hf' hf.1 (fun a ha => hv a (List.mem_append_left _ ha))
        (fun x hx => (hreg x hx).1)).mul
        (hg' hf.2 (fun a ha => hv a (List.mem_append_right _ ha))
          (fun x hx => (hreg x hx).2))
  | inv f hf' =>
      exact (hf' hf hv (fun x hx => (hreg x hx).1)).inv (fun x hx => (hreg x hx).2)
  | exp f hf' => exact (Complex.contDiff_exp (𝕜 := ℝ) (n := 1)).comp_contDiffOn (hf' hf hv hreg)
  | differentiate slot f hf' => exact (hf : False).elim

/-- A smooth-piece formula depends on its atom values pointwise. -/
theorem smoothPiece_eval_congr (v w : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (f : PacketFormula C) (hf : SmoothPiece f) (x : ComplexSpace (n + k))
    (h : ∀ a ∈ f.atoms, v a x = w a x) : f.eval v x = f.eval w x := by
  induction f with
  | constant c => rfl
  | coordinate j => exact (hf : False).elim
  | atom a => exact h a (by simp [PacketFormula.atoms])
  | add f g hf' hg' =>
      simp only [PacketFormula.eval,
        hf' hf.1 (fun a ha => h a (List.mem_append_left _ ha)),
        hg' hf.2 (fun a ha => h a (List.mem_append_right _ ha))]
  | mul f g hf' hg' =>
      simp only [PacketFormula.eval,
        hf' hf.1 (fun a ha => h a (List.mem_append_left _ ha)),
        hg' hf.2 (fun a ha => h a (List.mem_append_right _ ha))]
  | inv f hf' => simp only [PacketFormula.eval, hf' hf h]
  | exp f hf' => simp only [PacketFormula.eval, hf' hf h]
  | differentiate slot f hf' => exact (hf : False).elim

theorem coupledPiece_jet_contDiffOn (E : PacketEvaluation C T) (sign : Bool) (j p : Fin m)
    (ell : Space m)
    (V : FormulaEvaluation E (coupledFormula sign j p ell) ((T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩)) :
    ContDiffOn ℝ 1 (V.jet []) ( (T.geometry.room sign j).domain ∩ E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) := by
  have hopen : IsOpen ((T.geometry.room sign j).domain ∩
      E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩) :=
    ( Hilbert16.Separation.bandRoom_domain_isOpen (T.geometry.room sign j)).inter
      (E.domain_open sign _)
  have hord : ∀ z ∈ (T.geometry.room sign j).domain ∩
      E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩, z ∈ T.ordinary.domain :=
    fun z hz => (T.room_ordinary_range hz.1).1
  have hpath : ∀ z ∈ (T.geometry.room sign j).domain ∩
      E.domain sign ⟨j.castSucc, prefixCoefficients ell j⟩, z ∈ T.path.domain :=
    fun z hz => T.geometry.path_domain sign j hz.1
  rw [hopen.contDiffOn_iff]
  intro z hz
  obtain ⟨W, v, hWopen, hzinW, hrep, hreg, -⟩ := V.local_formula z hz
  have hv1 : ∀ a ∈ (coupledFormula sign j p ell).atoms, ContDiffOn ℝ 1 (v a) W := by
    intro a ha
    obtain ⟨r, -, hWr, heqr⟩ := hrep a ha
    exact (((a.function.smooth r).of_le (by simp)).mono hWr).congr heqr
  have hfv : ContDiffOn ℝ 1 ((coupledFormula sign j p ell).eval v) W :=
    smoothPiece_contDiffOn v _ (smoothPiece_coupledFormula sign j p ell) hv1 hreg
  have hcomp : ContDiffAt ℝ 1 (fun w => (coupledFormula sign j p ell).eval v (T.input w)) z :=
    (hfv.contDiffAt (hWopen.mem_nhds hzinW)).comp z
      (packetInput_contDiffAt (hord z hz) (hpath z hz))
  have hinC : ContinuousAt T.input z :=
    (packetInput_contDiffAt (hord z hz) (hpath z hz)).continuousAt
  refine hcomp.congr_of_eventuallyEq ?_
  unfold Filter.EventuallyEq
  filter_upwards [Filter.inter_mem (hopen.mem_nhds hz)
    (hinC.preimage_mem_nhds (hWopen.mem_nhds hzinW))] with w hw
  obtain ⟨W', v', hW'open, hzinW', hrep', -, hjet'⟩ := V.local_formula w hw.1
  have hxW : T.input w ∈ W := hw.2
  have hxW' : T.input w ∈ W' := hzinW'
  have hagree : (coupledFormula sign j p ell).eval v (T.input w) =
      (coupledFormula sign j p ell).eval v' (T.input w) := by
    refine smoothPiece_eval_congr v v' _ (smoothPiece_coupledFormula sign j p ell)
      (T.input w) ?_
    intro a ha
    obtain ⟨r, htag, hWr, heqr⟩ := hrep a ha
    obtain ⟨r', htag', hWr', heqr'⟩ := hrep' a ha
    calc v a (T.input w) = a.function.value r (T.input w) := heqr hxW
      _ = a.function.value r' (T.input w) :=
          a.function.overlap r r' (htag.trans htag'.symm) ⟨hWr hxW, hWr' hxW'⟩
      _ = v' a (T.input w) := (heqr' hxW').symm
  show V.jet [] w = (coupledFormula sign j p ell).eval v (T.input w)
  rw [hjet' [], hagree]
  rfl

end Hilbert16.PackageProofs.TerminalIsolation
