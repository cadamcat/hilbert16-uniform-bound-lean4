import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.SourcesData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-!
# Raw growth in the first band

Source: 03-separation.tex:149–172,435–500,1376–1394.
-/

noncomputable section

namespace Hilbert16.PackageProofs.CoupledGrowth

open Set Filter Asymptotics Hilbert16.Blueprint
open scoped Topology BigOperators

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m} {G : CoupledFamily A E p ell}

private theorem formula_eval_sum
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map (fun f => f.eval v x)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simpa only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
      List.map_cons, List.sum_cons] using congrArg (fun y => f.eval v x + y) ih

private theorem formula_eval_normalization_zero
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j (0 : Space m)).eval v x = 1 := by
  simp [PacketFormula.normalization, PacketFormula.eval, formula_eval_sum,
    List.map_ofFn, List.sum_ofFn]

private theorem liftedEvaluation_jet_nil_of_representative
    {s : ℕ} {g : LiftedFunction Tag s} {D : Set ℂ} {input : ℂ → ComplexSpace s}
    (V : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D)
    (r : g.Representative) (hr : input z ∈ g.domain r) (hlift : g.tag r = V.lift) :
    V.jet [] z = g.value r (input z) := by
  obtain ⟨W, r', _, hW, hlift', hlocal⟩ := V.locally_represented z hz
  obtain ⟨hr', hjet⟩ := hlocal z ⟨hW, hz⟩
  exact (hjet []).trans (g.overlap r' r (hlift'.trans hlift.symm) ⟨hr', hr⟩)

/-- The outer normalized formula is the actual selected raw packet,
as evaluated in compatible local ambient representatives. -/
theorem outer_formula_jet_nil_eq_raw {T : PacketTest F n b R}
    (evaluation : PacketEvaluation C T) (sign : Bool) (p : Fin m) (ell : Space m)
    {D : Set ℂ} (V : FormulaEvaluation evaluation (coupledFormula sign p p ell) D)
    {z : ℂ} (hz : z ∈ D) :
    V.jet [] z = (evaluation.raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
  let atom : PacketAtom C := .raw sign ⟨p.castSucc, prefixCoefficients ell p⟩
  have hatom : atom ∈ (coupledFormula sign p p ell).atoms := by
    simp [atom, coupledFormula, PacketFormula.atoms]
  obtain ⟨W, v, _, hW, hreps, _, hjet⟩ := V.local_formula z hz
  obtain ⟨r, htag, hdomain, heq⟩ := hreps atom hatom
  have hzero : (fun l : Fin m => if p ≤ l ∧ l < p then ell l else 0) = (0 : Space m) := by
    funext l
    have hnot : ¬ (p ≤ l ∧ l < p) := fun h => (not_lt_of_ge h.1) h.2
    simp [hnot]
  have hnormalization :
      (PacketFormula.normalization sign p
        (fun l : Fin m => if p ≤ l ∧ l < p then ell l else 0)).eval v (T.input z) = 1 := by
    rw [hzero]
    exact formula_eval_normalization_zero v sign p (T.input z)
  calc
    V.jet [] z = (coupledFormula sign p p ell).eval v (T.input z) := hjet []
    _ = v atom (T.input z) := by
      change v atom (T.input z) * _ = _
      rw [hnormalization, mul_one]
    _ = atom.function.value r (T.input z) := heq hW
    _ = _ := (liftedEvaluation_jet_nil_of_representative (atom.evaluation evaluation)
      (V.atom_domains atom hatom hz) r (hdomain hW) htag).symm


/-- At the first band, the coupled domain reaches only the first side. -/
theorem root_below_side (hp : p.val = 0) {i : ι} {sign : Bool} {z : ℂ}
    (hz : z ∈ coupledDomain (A.test i).geometry sign p) :
    signedHeight sign z < ((A.test i).geometry.room sign p).side z.re := by
  obtain ⟨j, hj, _, hstop⟩ := hz
  have hjp : j = p := Fin.ext (by have : j.val ≤ p.val := hj; omega)
  subst j
  simpa only [lt_self_iff_false, ite_false] using hstop

theorem root_coupled_value_rate (Q : CoupledQuantitativeControl G) (hp : p.val = 0)
    {i : ι} {sign : Bool} {z : ℂ} (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    z ∈ ((A.test i).geometry.room sign p).domain ∧
    (G.packet i sign).value z =
      ((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z ∧
    (G.packet i sign).rate p z = ((A.test i).geometry.determination sign p).scale p z := by
  obtain ⟨j, hjp, hband, _⟩ := id hz
  have hjeq : j = p := Fin.ext (by have : j.val ≤ p.val := hjp; omega)
  subst hjeq
  have hint : z ∈ coupledInterior (A.test i).geometry sign j j :=
    ⟨hband, fun h => absurd h (by omega), fun h => absurd h (lt_irrefl _)⟩
  refine ⟨hband, ?_, (G.packet i sign).rate_piece j le_rfl j z le_rfl hint hz⟩
  rw [(G.packet i sign).interior_identity j le_rfl z hint hz hwin]
  have hbelow : z ∈ ((A.test i).geometry.room sign j).belowSide :=
    ⟨hband, (root_below_side hp hz).le⟩
  have hdom : z ∈ (E i).domain sign ⟨j.castSucc, prefixCoefficients ell j⟩ :=
    (G.bounds.coverage i z hwin).1 sign _ (Or.inl ⟨j, _, rfl, Q.raw_labels sign j le_rfl, hbelow⟩)
  exact outer_formula_jet_nil_eq_raw (E i) sign j ell ((G.packet i sign).piece j le_rfl)
    ⟨hband, hdom⟩

/-- At the root index the raw packet bounds are already the coupled growth,
with no backstep beyond the window start. -/
noncomputable def rootCoupledGrowth (Q : CoupledQuantitativeControl G) (hp : p.val = 0) :
    CoupledGrowth G where
  constant := G.bounds.constant
  constant_positive := G.bounds.constant_positive
  backstep := 0
  backstep_nonnegative := le_rfl
  threshold := G.bounds.threshold
  threshold_expressions := G.bounds.threshold_expressions
  source_ready := fun _ _ h => h
  growth := by
    intro i sign z hstart hz hready
    have hwin : (A.test i).InWindow G.bounds.threshold z.re := ⟨by linarith, hready⟩
    obtain ⟨hband, hval, hrate⟩ := root_coupled_value_rate Q hp hz hwin
    have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
      ⟨hband, (root_below_side hp hz).le⟩
    rw [hval, hrate]
    exact G.bounds.raw_growth i sign p (prefixCoefficients ell p) [] Q.zeroth z
      ⟨⟨hbelow, hwin⟩, Or.inl ⟨p, _, rfl, Q.raw_labels sign p le_rfl, hbelow⟩⟩
  side_growth := by
    intro i sign z hstart hz hnear hready
    have hwin : (A.test i).InWindow G.bounds.threshold z.re := ⟨by linarith, hready⟩
    obtain ⟨_, hval, hrate⟩ := root_coupled_value_rate Q hp hz hwin
    rw [hval, hrate]
    exact G.bounds.side_growth i sign p (prefixCoefficients ell p) [] Q.zeroth z
      ⟨hnear, hwin⟩
      (Or.inl ⟨p, _, rfl, Q.raw_labels sign p le_rfl, BandRoom.fringe_subset_belowSide _ hnear⟩)
  safe_columns := by
    intro i a hstart hstarts hready
    have hpath : (A.test i).geometry.commonStart < a := by
      have h := hstarts true p
      rw [(A.test i).geometry.common_start] at h
      exact h
    obtain ⟨u, hu, hsafe⟩ := G.bounds.safe_columns i a hpath hready
    refine ⟨u, hu, ?_⟩
    intro sign z hz hre hzready
    have hwin : (A.test i).InWindow G.bounds.threshold z.re :=
      ⟨by linarith [hu.1], hzready⟩
    obtain ⟨hband, hval, hrate⟩ := root_coupled_value_rate Q hp hz hwin
    have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
      ⟨hband, (root_below_side hp hz).le⟩
    rw [hval, hrate]
    exact hsafe.growth sign p (prefixCoefficients ell p) [] Q.zeroth z hbelow hre hwin
      (Or.inl ⟨p, _, rfl, Q.raw_labels sign p le_rfl, hbelow⟩)


end Hilbert16.PackageProofs.CoupledGrowth
