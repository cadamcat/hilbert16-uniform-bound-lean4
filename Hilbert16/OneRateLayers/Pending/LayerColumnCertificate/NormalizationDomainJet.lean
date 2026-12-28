import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ImplicitRoots.Defects
import Hilbert16.OneRateLayers.FlagChart
import Hilbert16.OneRateLayers.Pending.ExpFlagLogarithms
/-! # Ambient normalization jets on flag charts -/

noncomputable section

namespace Hilbert16.OneRateLayers

open Set Hilbert16.Blueprint

/-- Evaluation of a finite sum of packet formulas is the sum of the evaluations of its
summands. -/
private theorem eval_sum_formula {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    PacketFormula.eval v (PacketFormula.sum fs) x =
      (fs.map fun f => PacketFormula.eval v f x).sum := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.eval]
  | cons f fs ih =>
    change PacketFormula.eval v (PacketFormula.add f (PacketFormula.sum fs)) x = _
    simp only [PacketFormula.eval, List.map_cons, List.sum_cons, ih]

/-- The normalization formula evaluates to the exponential of the weighted sum of the
exponentials of its logarithm atoms. -/
private theorem eval_normalization_formula {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b}
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (sign : Bool) (j : Fin m) (ν : Space m)
    (x : ComplexSpace (n + k)) :
    PacketFormula.eval v (PacketFormula.normalization sign j ν) x =
      Complex.exp (∑ i, (ν i : ℂ) * Complex.exp (v (PacketAtom.logarithm sign j i) x)) := by
  simp only [PacketFormula.normalization, PacketFormula.eval]
  rw [eval_sum_formula, List.map_ofFn, List.sum_ofFn]
  congr 1

/-- Each logarithm atom occurs among the atoms of the normalization formula. -/
private theorem logarithm_mem_atoms_normalization {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore Tag F n b}
    (sign : Bool) (j i : Fin m) (ν : Space m) :
    PacketAtom.logarithm (C := C) sign j i ∈ (PacketFormula.normalization sign j ν).atoms := by
  have hsum : ∀ (fs : List (PacketFormula C)) (f : PacketFormula C), f ∈ fs →
      ∀ a ∈ f.atoms, a ∈ (PacketFormula.sum fs).atoms := by
    intro fs
    induction fs with
    | nil => intro f hf; simp at hf
    | cons g fs ih =>
      intro f hf a ha
      change a ∈ (PacketFormula.add g (PacketFormula.sum fs)).atoms
      rcases List.mem_cons.mp hf with rfl | hf'
      · simp only [PacketFormula.atoms, List.mem_append]
        exact Or.inl ha
      · simp only [PacketFormula.atoms, List.mem_append]
        exact Or.inr (ih f hf' a ha)
  simp only [PacketFormula.normalization, PacketFormula.atoms]
  exact hsum _ _ ((List.mem_ofFn' _ _).2 ⟨i, rfl⟩) _ (by simp [PacketFormula.atoms])

/-- Take Norm.local_formula at z on its open neighbourhood W. For each logarithm
atom, the selected representative is a flagLogarithm representative. On W its
exponential is flagScales E, by exp_flagLogarithms and the representative's domain.
normalization_eval therefore identifies the local formula with the displayed
exponential on W. Apply complexIndependentJet_congr on this neighbourhood.
Source: `04-calculus.tex:95–109,315–354`. -/
theorem chartNormalization_formula_jet_eq
    {a m n k : ℕ} {K : ScalarKernel a} {F : FlagSignature m k} {b : Space n}
    {model : PrimitiveCertificate K} {D : RealFlagCoordinates F n b}
    {A : PrimitiveFlagMap model D} {word : List (Fin a)} {array : PairedArray m n b}
    {E : FlagChartExtension D} (J : FlagRawJet A word array E) (hm : 0 < m)
    {Rq : PacketRequest m n k b} {T : PacketTest F n b Rq}
    (Ev : PacketEvaluation (J.toCore hm) T) (sign : Bool) (r : NormalizationRequest m)
    (Norm : FormulaEvaluation Ev (PacketFormula.normalization sign r.band r.exponent)
      (T.geometry.room sign r.band).domain)
    (wd : List (ComplexDerivativeSlot (n + k))) {z : ℂ}
    (hz : z ∈ (T.geometry.room sign r.band).domain) :
    Norm.jet wd z = complexIndependentJet wd
      (fun x => Complex.exp (∑ l, (r.exponent l : ℂ) * flagScales E x l)) (T.input z) := by
  obtain ⟨W, v, hW, hzW, hatom, -, hjet⟩ := Norm.local_formula z hz
  have hEq : Set.EqOn (PacketFormula.eval v (PacketFormula.normalization sign r.band r.exponent))
      (fun x => Complex.exp (∑ l, (r.exponent l : ℂ) * flagScales E x l)) W := by
    intro x hx
    dsimp only
    rw [eval_normalization_formula]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    obtain ⟨ρ, -, hρdom, hρv⟩ :=
      hatom _ (logarithm_mem_atoms_normalization (C := J.toCore hm) sign r.band i r.exponent)
    have hxd : x ∈ flagLogDomain E ρ := hρdom hx
    rw [hρv hx]
    congr 1
    exact exp_flagLogarithms E ρ hxd i
  rw [hjet wd]
  exact Hilbert16.ImplicitRoots.complexIndependentJet_congr hW hEq wd hzW

end Hilbert16.OneRateLayers
