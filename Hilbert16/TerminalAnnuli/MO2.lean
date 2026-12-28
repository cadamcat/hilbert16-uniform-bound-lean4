import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Subdivision.ScalarForms
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.TerminalAnnuli.AnnulusData
import Hilbert16.TerminalAnnuli.ArgsBundle
import Hilbert16.TerminalAnnuli.GenAct
import Hilbert16.TerminalAnnuli.GenTower
import Hilbert16.TerminalAnnuli.L3Factor
import Hilbert16.TerminalAnnuli.L3ShiftOp
import Hilbert16.TerminalAnnuli.L3Zero
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
import Hilbert16.TerminalAnnuli.LitAtlas
import Hilbert16.TerminalAnnuli.LiteralCharts
import Hilbert16.TerminalAnnuli.LogLayerField
import Hilbert16.TerminalAnnuli.LogLayerSpec
import Hilbert16.TerminalAnnuli.LogReverse
import Hilbert16.TerminalAnnuli.LogSpec
import Hilbert16.TerminalAnnuli.MG1
import Hilbert16.TerminalAnnuli.MG3
import Hilbert16.TerminalAnnuli.MO1
import Hilbert16.TerminalAnnuli.MxB3
import Hilbert16.TerminalAnnuli.MxBIdx
import Hilbert16.TerminalAnnuli.ShortSys
import Hilbert16.TerminalAnnuli.ShortTower
import Hilbert16.TerminalAnnuli.StepBundle
import Hilbert16.TerminalAnnuli.StepFlow
import Hilbert16.TerminalAnnuli.StepSubst
/-!
# Mixed-trimmed one-rate letters: admitted sets, margins and invariance

The admitted set: the operation balls, both trim towers and the exponential
balls of the trimmed amplitudes. The kernel admission set: the one-rate
room margins of the argument coordinates. The ties are regular there, the
sets are open and complete for finitely many margins, and the ties and
margins do not read the blocks they must not read.
-/

noncomputable section

namespace Hilbert16.TerminalAnnuli

open Hilbert16.Blueprint Set Metric Filter
open scoped Topology

variable {d a : ℕ} {A : PolynomialFieldFamily d a} {P : ScalarIdentityPiece A}
variable (L0 : LiteralChartPresentation P) {P' : ScalarIdentityPiece A}
  (hu : LitWitness L0 P')
variable (i j : Fin L0.count)
variable {ε : ℝ} (N : AnnulusData P' ε) (Z : L3CellData (shortAtlas L0 hu) N)
variable {mL mR oL oR : ℕ} (D : LogSpecData mL mR N.profiles.count N.factor.ordinaryCount)
variable (LO : LogLayerData oL oR Z.S0.card N.profiles.count N.factor.ordinaryCount)
  (M : LayerRoom LO.spec) (hthr : 0 < M.thr)
  (lib : RetestablePrimitiveLibrary (.layer LO.spec (M.certificate hthr)))
variable (Δ : ℝ)
variable (Bf : StepBox D.spec) (Nf : ℕ) (Rf : ℝ) (hRf : 0 < Rf)
variable (Bb : StepBox D.reverse.spec) (Nb : ℕ) (Rb : ℝ) (hRb : 0 < Rb)
variable (R' : ℝ) (hR' : 0 < R')

local notation "Q" => moCall L0 hu i j N Z LO M hthr lib
local notation "NA" => oNa oL oR N.factor.ordinaryCount Z.S0.card

/-- The exponential-ball margins of the trimmed amplitudes. -/
def moBall : Fin N.profiles.count × Bool → TerminalExpression Q
  | (q, true) => negOne (.mul (.mul (.constant (moBe L0 hu N Z LO q))
      (moIF L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf)) (.constant R'⁻¹))
  | (q, false) => posOne (.mul (.mul (.constant (moBe L0 hu N Z LO q))
      (moIF L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf)) (.constant R'⁻¹))

/-- The admitted set. -/
def moExt : Set (Space (moDim L0 hu i j N Z (oL := oL) (oR := oR))) :=
  {z | z ∈ mgExtB L0 hu i j N Z 1 NA Q ∧
    z ∈ gV (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf) Bf Nf Nf ∧
    z ∈ gV (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb) Bb Nb Nb ∧
    ∀ ι, 0 < (moBall L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' ι).eval z}

section Reg

variable (hNf : 0 < Nf) (hNb : 0 < Nb)
include hNf

theorem moIF_reg (z : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR)))
    (hz : z ∈ gV (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf) Bf Nf Nf) :
    (moIF L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf).RegularAt z :=
  (gV_reg (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf) Bf Nf hNf Nf le_rfl).2 z hz

theorem moBall_contAt (z : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR)))
    (hz : z ∈ gV (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf) Bf Nf Nf) (ι) :
    ContinuousAt (fun z => (moBall L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' ι).eval z) z := by
  have h := (Hilbert16.MatchingSystems.TerminalExpression.analyticAt_eval _
    (moIF_reg L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf hNf z hz)).continuousAt
  rcases ι with ⟨l, _ | _⟩
  · simp only [moBall, posOne_eval, TerminalExpression.eval]
    exact continuousAt_const.add ((continuousAt_const.mul h).mul continuousAt_const)
  · simp only [moBall, negOne_eval, TerminalExpression.eval]
    exact continuousAt_const.add (continuousAt_const.mul
      ((continuousAt_const.mul h).mul continuousAt_const))

include hNb

theorem moExt_open : IsOpen (moExt L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R') := by
  set Vf := gV (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf) Bf Nf Nf
  have hVf : IsOpen Vf := (gV_reg _ Bf Nf hNf Nf le_rfl).1
  have hVb := (gV_reg (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb) Bb Nb hNb Nb le_rfl).1
  have hball : ∀ ι, IsOpen (Vf ∩ (fun z => (moBall L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R'
      ι).eval z) ⁻¹' Ioi 0) := fun ι =>
    ContinuousOn.isOpen_inter_preimage (fun z hz =>
      (moBall_contAt L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hNf z hz ι).continuousWithinAt)
      hVf isOpen_Ioi
  have e : moExt L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' =
      mgExtB L0 hu i j N Z 1 NA Q ∩ (Vf ∩ (gV (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb)
        Bb Nb Nb ∩ ⋂ ι, (Vf ∩ (fun z => (moBall L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R'
          ι).eval z) ⁻¹' Ioi 0))) := by
    ext z
    simp only [moExt, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage, mem_Ioi]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨h0, h1, h2, fun ι => ⟨h1, h3 ι⟩⟩
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨h0, h1, h2, fun ι => (h3 ι).2⟩
  rw [e]
  exact (mgExtB_open L0 hu i j N Z 1 NA Q).inter
    (hVf.inter (hVb.inter (isOpen_iInter_of_finite hball)))

end Reg

theorem moBall_lt (z : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR)))
    (hz : ∀ ι, 0 < (moBall L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' ι).eval z)
    (q : Fin N.profiles.count) :
    (fun _ : Fin 1 => moBe L0 hu N Z LO q * (moIF L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf).eval z) ∈
      ball (expOp R' hR').center (expOp R' hR').radius := by
  have h0 := hz (q, true)
  have h1 := hz (q, false)
  simp only [moBall, negOne_eval, posOne_eval, TerminalExpression.eval] at h0 h1
  have habs := abs_lt_one_of_pairs _ h0 h1
  rw [abs_mul, abs_inv, abs_of_pos hR', ← div_eq_mul_inv, div_lt_one hR'] at habs
  rw [expOp_mem]
  exact habs

theorem moLenE_reg (z : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR))) :
    (moLenE L0 hu i j N Z LO M hthr lib Δ).RegularAt z := ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩

theorem moψB_reg (z : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR)))
    (hz : z ∈ mgExtB L0 hu i j N Z 1 NA Q) (q : Fin (3 + 1)) :
    (moψB L0 hu i j N Z LO M hthr lib Δ q).RegularAt z := by
  refine Fin.addCases (fun q3 => ?_) (fun _ => ?_) q
  · simp only [moψB, Fin.append_left]
    exact mgψ3_reg L0 hu i j N Z 1 NA Q z hz q3
  · simp only [moψB, Fin.append_right]
    exact ⟨mgψ3_reg L0 hu i j N Z 1 NA Q z hz 2, moLenE_reg L0 hu i j N Z LO M hthr lib Δ z⟩

theorem moAmp_reg (hNf : 0 < Nf) (z : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR)))
    (hz : z ∈ moExt L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R')
    (c : ℝ) (w : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR))) (q : Fin N.profiles.count) :
    (moAmp L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR' c w (moBe L0 hu N Z LO q) q).RegularAt z :=
  ⟨trivial, ⟨trivial, ⟨fun _ => ⟨trivial, moIF_reg L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf hNf z hz.2.1⟩,
    moBall_lt L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hR' z hz.2.2.2 q⟩⟩⟩

theorem moψE_reg (hNf : 0 < Nf) (hNb : 0 < Nb) (z : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR)))
    (hz : z ∈ moExt L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R') (q : Fin (NA + 1)) :
    (moψE L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' q).RegularAt z := by
  have hF := moIF_reg L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf hNf z hz.2.1
  have hB : (moIB L0 hu i j N Z D LO M hthr lib Δ Bb Nb Rb hRb).RegularAt z :=
    (gV_reg (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb) Bb Nb hNb Nb le_rfl).2 z hz.2.2.1
  have hA := moAmp_reg L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' hR' hNf z hz
  refine Fin.addCases (fun q1 => ?_) (fun _ => ?_) q
  · simp only [moψE, Fin.append_left]
    refine Fin.addCases (fun _ => ?_) (Fin.addCases (fun l => ?_) (Fin.addCases (fun l => ?_)
      (Fin.addCases (fun _ => ?_) (fun s => ?_)))) q1
    · simp only [moArgs, Fin.addCases_left]
      exact ⟨trivial, moLenE_reg L0 hu i j N Z LO M hthr lib Δ z⟩
    · simp only [moArgs, Fin.addCases_left, Fin.addCases_right]
      exact hA _ _ _
    · simp only [moArgs, Fin.addCases_left, Fin.addCases_right]
      exact hA _ _ _
    · simp only [moArgs, Fin.addCases_left, Fin.addCases_right]
      trivial
    · simp only [moArgs, Fin.addCases_right]
      induction s using Fin.lastCases with
      | last => simp only [moParE, Fin.lastCases_last]; exact ⟨trivial, trivial⟩
      | cast t =>
        simp only [moParE, Fin.lastCases_castSucc]
        refine Fin.addCases (fun u => ?_) (fun s' => ?_) t
        · simp only [Fin.addCases_left]
          induction u using Fin.lastCases with
          | last => simp only [Fin.lastCases_last]; trivial
          | cast l => simp only [Fin.lastCases_castSucc]; trivial
        · simp only [Fin.addCases_right]
          exact hA _ _ _
  · simp only [moψE, Fin.append_right]
    exact ⟨⟨trivial, ⟨⟨trivial, trivial⟩, hB⟩⟩, ⟨⟨trivial, ⟨trivial, ⟨⟨trivial, trivial⟩, hF⟩⟩⟩,
      ⟨trivial, trivial⟩⟩⟩

/-- The margin index of the admitted set. -/
abbrev moMIdx (K mL mR k r Nf Nb : ℕ) : Type :=
  ((Fin K × Bool) ⊕ (Fin K × Bool) ⊕ (Fin K × Bool)) ⊕
    ((UIdx mL mR (k + 1) Nf ⊕ Fin Nf ⊕ Fin Nf) ⊕ (UIdx mR mL (k + 1) Nb ⊕ Fin Nb ⊕ Fin Nb) ⊕
      (Fin r × Bool))

/-- The margins of the admitted set. -/
def moM : moMIdx (N.factor.ordinaryCount + Z.S0.card) mL mR N.factor.ordinaryCount
    N.profiles.count Nf Nb → TerminalExpression Q
  | .inl (.inl ι) => mgSM (Qc := Q) L0 hu i j N Z 1 NA 1 ι
  | .inl (.inr (.inl ι)) => mgSM (Qc := Q) L0 hu i j N Z 1 NA 3 ι
  | .inl (.inr (.inr ι)) => mgBM (Qc := Q) L0 hu i j N Z 1 NA ι
  | .inr (.inl (.inl ι)) => uM (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf) Bf Nf ι
  | .inr (.inl (.inr (.inl m))) => inNeg (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf) Bf Nf m
  | .inr (.inl (.inr (.inr m))) => inPos (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf) Bf Nf m
  | .inr (.inr (.inl (.inl ι))) => uM (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb) Bb Nb ι
  | .inr (.inr (.inl (.inr (.inl m)))) => inNeg (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb) Bb Nb m
  | .inr (.inr (.inl (.inr (.inr m)))) => inPos (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb) Bb Nb m
  | .inr (.inr (.inr ι)) => moBall L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' ι

theorem moM_pos (z : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR)))
    (hz : z ∈ moExt L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R') (ι) :
    0 < (moM L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ι).eval z := by
  obtain ⟨⟨h1, h3, hb⟩, hf, hbw, hball⟩ := hz
  rcases ι with (ι | ι | ι) | ((ι | m | m) | (ι | m | m) | ι)
  · exact h1 ι
  · exact h3 ι
  · exact hb ι
  · exact hf.1 ι
  · exact (hf.2 m m.isLt).1
  · exact (hf.2 m m.isLt).2
  · exact hbw.1 ι
  · exact (hbw.2 m m.isLt).1
  · exact (hbw.2 m m.isLt).2
  · exact hball ι

theorem moExt_iff (z : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR))) :
    z ∈ moExt L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ↔
      ∀ ι, 0 < (moM L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ι).eval z := by
  refine ⟨fun hz ι => moM_pos L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' z hz ι,
    fun h => ?_⟩
  exact ⟨⟨fun ι => h (.inl (.inl ι)), fun ι => h (.inl (.inr (.inl ι))),
    fun ι => h (.inl (.inr (.inr ι)))⟩,
    ⟨fun ι => h (.inr (.inl (.inl ι))),
      fun m _ => ⟨h (.inr (.inl (.inr (.inl m)))), h (.inr (.inl (.inr (.inr m))))⟩⟩,
    ⟨fun ι => h (.inr (.inr (.inl (.inl ι)))),
      fun m _ => ⟨h (.inr (.inr (.inl (.inr (.inl m))))), h (.inr (.inr (.inl (.inr (.inr m)))))⟩⟩,
    fun ι => h (.inr (.inr (.inr ι)))⟩

theorem moM_reg (hNf : 0 < Nf) (hNb : 0 < Nb) (z : Space (moDim L0 hu i j N Z (oL := oL) (oR := oR)))
    (hz : z ∈ moExt L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R') (ι) :
    (moM L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ι).RegularAt z := by
  have hF := moIF_reg L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf hNf z hz.2.1
  obtain ⟨⟨h1, -, -⟩, hf, hbw, -⟩ := hz
  rcases ι with (ι | ι | ι) | ((ι | m | m) | (ι | m | m) | ⟨l, _ | _⟩)
  · exact ballM_reg _ _ _ z (mgSArgs_reg L0 hu i j N Z 1 NA Q 1 z) ι
  · exact ballM_reg _ _ _ z (mgSArgs_reg L0 hu i j N Z 1 NA Q 3 z) ι
  · exact ballM_reg _ _ _ z (mgBArgs_reg L0 hu i j N Z 1 NA Q z h1) ι
  · exact uM_regular _ Bf Nf z hf.1 ι
  · exact (inputs_regular _ Bf Nf hNf z hf m).1
  · exact (inputs_regular _ Bf Nf hNf z hf m).2
  · exact uM_regular _ Bb Nb z hbw.1 ι
  · exact (inputs_regular _ Bb Nb hNb z hbw m).1
  · exact (inputs_regular _ Bb Nb hNb z hbw m).2
  · exact posOne_reg ⟨⟨trivial, hF⟩, trivial⟩
  · exact negOne_reg ⟨⟨trivial, hF⟩, trivial⟩

theorem moExt_complete (hNf : 0 < Nf) (hNb : 0 < Nb)
    (zs : ℕ → Space (moDim L0 hu i j N Z (oL := oL) (oR := oR))) (b)
    (hlim : Tendsto zs atTop (𝓝 b))
    (hm : ∀ ι, ∃ c : ℝ, 0 < c ∧ ∀ n,
      c ≤ (moM L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' ι).eval (zs n)) :
    b ∈ moExt L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf Bb Nb Rb hRb R' := by
  have h1 : ∀ ι, 0 < (mgSM (Qc := Q) L0 hu i j N Z 1 NA 1 ι).eval b := fun ι =>
    pos_of_limit ((mgSM_cont L0 hu i j N Z 1 NA Q 1 ι).continuousAt) hlim (hm (.inl (.inl ι)))
  have h3 : ∀ ι, 0 < (mgSM (Qc := Q) L0 hu i j N Z 1 NA 3 ι).eval b := fun ι =>
    pos_of_limit ((mgSM_cont L0 hu i j N Z 1 NA Q 3 ι).continuousAt) hlim (hm (.inl (.inr (.inl ι))))
  have hb : ∀ ι, 0 < (mgBM (Qc := Q) L0 hu i j N Z 1 NA ι).eval b := fun ι =>
    pos_of_limit (ballM_contAt _ _ _ b (mgBArgs_reg L0 hu i j N Z 1 NA Q b h1) ι) hlim
      (hm (.inl (.inr (.inr ι))))
  have hf : b ∈ gV (moTf L0 hu i j N Z D LO M hthr lib Δ Rf hRf) Bf Nf Nf :=
    gV_complete _ Bf Nf hNf zs b hlim (fun ι => hm (.inr (.inl (.inl ι))))
      (fun m => hm (.inr (.inl (.inr (.inl m))))) (fun m => hm (.inr (.inl (.inr (.inr m)))))
  have hbw : b ∈ gV (moTb L0 hu i j N Z D LO M hthr lib Δ Rb hRb) Bb Nb Nb :=
    gV_complete _ Bb Nb hNb zs b hlim (fun ι => hm (.inr (.inr (.inl (.inl ι)))))
      (fun m => hm (.inr (.inr (.inl (.inr (.inl m))))))
      (fun m => hm (.inr (.inr (.inl (.inr (.inr m))))))
  exact ⟨⟨h1, h3, hb⟩, hf, hbw, fun ι => pos_of_limit
    (moBall_contAt L0 hu i j N Z D LO M hthr lib Δ Bf Nf Rf hRf R' hNf b hf ι) hlim
      (hm (.inr (.inr (.inr ι))))⟩

end Hilbert16.TerminalAnnuli
