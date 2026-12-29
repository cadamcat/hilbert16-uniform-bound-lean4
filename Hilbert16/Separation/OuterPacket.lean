import Hilbert16.PackageProofs.SourceEnvelope.Top.SecondaryCosine
import Hilbert16.Separation.BoundedWeights
import Hilbert16.Blueprint.FlagCalculus.ZeroUpgrade.Part1
import Hilbert16.Separation.RawLogGluing
import Hilbert16.Separation.ProxyPhaseStrip
import Hilbert16.Separation.ForwardDomains
/-!
The preceding fringe lies in the pure outer coupled piece. Its value is
exactly the selected raw packet, since the outer normalization is empty.
The original fringe width also places large-slope targets in the central
region of the current proxy logarithm. Source: §3, lines 901–981.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology BigOperators

namespace Hilbert16.Separation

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

/-- Every requested preceding-fringe target lies in the original pure
outer piece, strictly above its entering collar. -/
theorem precedingFringeTargets_mem_outer_interior (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} (hp : 0 < p.val) {z : ℂ}
    (hz : z ∈ precedingFringeTargets B i sign hp) :
    z ∈ coupledInterior (A.test i).geometry sign p p := by
  have hnext : (previousLevel p hp).val + 1 < m := by
    dsimp only [previousLevel]
    omega
  have hindex : (⟨(previousLevel p hp).val + 1, hnext⟩ : Fin m) = p := by
    apply Fin.ext
    dsimp only [previousLevel]
    omega
  have hband := (A.test i).geometry.fringe_overlap sign (previousLevel p hp) hnext hz.2.1
  rw [hindex] at hband
  refine ⟨hband, ?_, ?_⟩
  · intro hp'
    exact hz.2.2
  · exact fun h => (lt_irrefl p h).elim

/-- On the requested preceding fringe in the forward window the proxy family's value
is exactly the original raw packet at the selected prefix. -/
theorem proxyValue_eq_raw_on_precedingFringe (B : CoupledProxyFamily G)
    {i : ι} {sign : Bool} (hp : 0 < p.val) {z : ℂ}
    (hz : z ∈ precedingFringeTargets B i sign hp)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re) :
    B.value i z = ((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
  have hint := precedingFringeTargets_mem_outer_interior B hp hz
  have hzc := (B.narrowing i).coupled_subset sign hz.1
  rw [B.value_on i sign hz.1, (G.packet i sign).interior_identity p le_rfl z hint hzc hwin]
  have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
    ⟨hint.1, (coupledClosedInterior_below_own_side (A.test i).geometry le_rfl
      (coupledInterior_subset_closedInterior _ _ _ _ hint) hzc).le⟩
  exact outer_formula_jet_nil_eq_raw (E i) sign p ell ((G.packet i sign).piece p le_rfl)
    ⟨hint.1, (G.packet i sign).piece_domain p le_rfl z ⟨hbelow, hwin⟩
      (fun h => absurd h (lt_irrefl p))⟩

/-- The supplied bounded-slope suppression already controls the actual
raw target, with unchanged common constants and threshold. -/
theorem exists_bounded_slope_raw_suppression (B : CoupledProxyFamily G)
    (bounded : BoundedSlopeSuppression G B) {M : ℝ} (hM : 0 < M) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∃ far : CoupledFarThreshold G,
      ∀ i sign (hp : 0 < p.val) z, z ∈ precedingFringeTargets B i sign hp →
        (A.test i).workingAnchor ≤ z.re → far.threshold.Ready (A.test i).path z.re →
        precedingSlope (A.test i).path p hp z.re ≤ M →
        ‖((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z‖ ≤
          K * Real.exp (-c * (A.test i).path.joinCost (previousLevel p hp) z.re) := by
  obtain ⟨K, c, hK, hc, far, hbound⟩ := bounded.fringe M hM
  refine ⟨K, c, hK, hc, far, ?_⟩
  intro i sign hp z hz hanchor hready hslope
  rw [← proxyValue_eq_raw_on_precedingFringe B hp hz
    ⟨(sub_le_self _ R.backstep_nonnegative).trans hanchor, far.packet_ready i z.re hready⟩]
  exact hbound i sign hp z hz hanchor hready hslope

end Hilbert16.Separation
