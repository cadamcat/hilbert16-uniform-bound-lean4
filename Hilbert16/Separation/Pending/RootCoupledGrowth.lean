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
import Hilbert16.PackageProofs.CoupledGrowth.Top
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.HolomorphicProxies.Top
import Hilbert16.PackageProofs.SourceEnvelope.Top
import Hilbert16.Separation.SourceGeometry
/-!
The coupled growth bound at the first band.

No exponent is selected before the first band, so the coupled function is
the raw root packet there. Its raw growth, side and safe-column estimates are
then exactly the coupled ones, with no backstep and with the raw constants.
Source: 03-separation.tex:149–172, 270–294, 435–451.
-/

open Set Filter Hilbert16.Blueprint
open scoped Topology

namespace Hilbert16.Separation

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {R : PacketRequest m n k b} {ι : Type}
  {A : ControlledPacketTests F b R ι} {E : ∀ i, PacketEvaluation C (A.test i)}
  {p : Fin m} {ell : Space m}

theorem rootGrowth_formula_eval_sum
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map (fun f => f.eval v x)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simpa only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
      List.map_cons, List.sum_cons] using congrArg (fun y => f.eval v x + y) ih

/-- The empty normalization evaluates to one. -/
theorem rootGrowth_normalization_zero_eval
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (sign : Bool) (j : Fin m) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j (0 : Space m)).eval v x = 1 := by
  simp [PacketFormula.normalization, PacketFormula.eval, rootGrowth_formula_eval_sum,
    List.map_ofFn, List.sum_ofFn]

/-- A lifted evaluation agrees with every representative carrying its lift. -/
theorem rootGrowth_jet_nil_of_representative
    {s : ℕ} {g : LiftedFunction Tag s} {D : Set ℂ} {input : ℂ → ComplexSpace s}
    (V : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D)
    (r : g.Representative) (hr : input z ∈ g.domain r) (hlift : g.tag r = V.lift) :
    V.jet [] z = g.value r (input z) := by
  obtain ⟨W, r', _, hW, hlift', hlocal⟩ := V.locally_represented z hz
  obtain ⟨hr', hjet⟩ := hlocal z ⟨hW, hz⟩
  exact (hjet []).trans (g.overlap r' r (hlift'.trans hlift.symm) ⟨hr', hr⟩)

/-- The outer coupled formula has an empty normalization, so its value is the
selected raw packet. -/
theorem rootGrowth_outer_formula_jet_nil {T : PacketTest F n b R}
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
    exact rootGrowth_normalization_zero_eval v sign p (T.input z)
  calc
    V.jet [] z = (coupledFormula sign p p ell).eval v (T.input z) := hjet []
    _ = v atom (T.input z) := by
      change v atom (T.input z) * _ = _
      rw [hnormalization, mul_one]
    _ = atom.function.value r (T.input z) := heq hW
    _ = _ := (rootGrowth_jet_nil_of_representative (atom.evaluation evaluation)
      (V.atom_domains atom hatom hz) r (hdomain hW) htag).symm

/-- At the first band the coupled domain is the outer room below its side. -/
theorem mem_room_of_mem_coupledDomain_root {P : FreePath F} (geom : AngularGeometry P)
    (sign : Bool) (hp : p.val = 0) {z : ℂ} (hz : z ∈ coupledDomain geom sign p) :
    z ∈ (geom.room sign p).domain := by
  obtain ⟨j, hj, hzj, _⟩ := hz
  have hjp : j = p := Fin.ext (by have := Fin.le_def.mp hj; omega)
  subst hjp
  exact hzj

/-- At the first band every point of the outer room is in its pure interior. -/
theorem mem_coupledInterior_root {P : FreePath F} (geom : AngularGeometry P)
    (sign : Bool) (hp : p.val = 0) {z : ℂ} (hz : z ∈ (geom.room sign p).domain) :
    z ∈ coupledInterior geom sign p p :=
  ⟨hz, fun h => absurd h (by omega), fun h => absurd h (lt_irrefl p)⟩

/-- The coupled value at the first band is the raw root packet. The raw root label is
requested, so its evaluation domain covers the window points of its band.
Source: 03-separation.tex:91–112,435–451; 04-calculus.tex:46–77. -/
theorem coupled_value_eq_raw_root (G : CoupledFamily A E p ell) (hp : p.val = 0)
    (i : ι) (sign : Bool) {z : ℂ} (hz : z ∈ coupledDomain (A.test i).geometry sign p)
    (hwin : (A.test i).InWindow G.bounds.threshold z.re)
    (hlabel : (sign, (⟨p.castSucc, prefixCoefficients ell p⟩ : PacketLabel m)) ∈ R.labels) :
    (G.packet i sign).value z =
      ((E i).raw sign ⟨p.castSucc, prefixCoefficients ell p⟩).jet [] z := by
  have hroom := mem_room_of_mem_coupledDomain_root (A.test i).geometry sign hp hz
  have hint := mem_coupledInterior_root (A.test i).geometry sign hp hroom
  rw [(G.packet i sign).interior_identity p le_rfl z hint hz hwin]
  have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
    ⟨hroom, (coupledDomain_below_outer_side _ hz).le⟩
  have hdom : z ∈ (E i).domain sign ⟨p.castSucc, prefixCoefficients ell p⟩ :=
    (G.bounds.coverage i z hwin).1 sign _ (Or.inl ⟨p, _, rfl, hlabel, hbelow⟩)
  exact rootGrowth_outer_formula_jet_nil (E i) sign p ell
    ((G.packet i sign).piece p le_rfl) ⟨hroom, hdom⟩

/-- The coupled outer rate at the first band is the root determination's scale. -/
theorem coupled_rate_eq_scale_root (G : CoupledFamily A E p ell) (hp : p.val = 0)
    (i : ι) (sign : Bool) {z : ℂ} (hz : z ∈ coupledDomain (A.test i).geometry sign p) :
    (G.packet i sign).rate p z = ((A.test i).geometry.determination sign p).scale p z := by
  have hroom := mem_room_of_mem_coupledDomain_root (A.test i).geometry sign hp hz
  have hint := mem_coupledInterior_root (A.test i).geometry sign hp hroom
  exact (G.packet i sign).rate_piece p le_rfl p z le_rfl hint hz

/-- The coupled growth bound at the first band: the raw estimates, with no
backstep, the raw constant and the raw threshold.
Source: 03-separation.tex:149–172, 435–451. -/
theorem exists_coupled_raw_growth_root_within (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0) : ∃ g : CoupledGrowth G, g.backstep = 0 := by
  have hlabel : ∀ sign, (sign, (⟨p.castSucc, prefixCoefficients ell p⟩ : PacketLabel m)) ∈
      R.labels := fun sign => Q.raw_labels sign p le_rfl
  refine ⟨{
    constant := G.bounds.constant
    constant_positive := G.bounds.constant_positive
    backstep := 0
    backstep_nonnegative := le_rfl
    threshold := G.bounds.threshold
    threshold_expressions := G.bounds.threshold_expressions
    source_ready := fun _ _ h => h
    growth := ?_
    side_growth := ?_
    safe_columns := ?_ }, rfl⟩
  · intro i sign z hstart hz hready
    have hwin : (A.test i).InWindow G.bounds.threshold z.re := ⟨by linarith, hready⟩
    have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
      ⟨mem_room_of_mem_coupledDomain_root (A.test i).geometry sign hp hz,
        (coupledDomain_below_outer_side _ hz).le⟩
    rw [coupled_value_eq_raw_root G hp i sign hz hwin (hlabel sign),
      coupled_rate_eq_scale_root G hp i sign hz]
    exact G.bounds.raw_growth i sign p (prefixCoefficients ell p) [] Q.zeroth z
      ⟨⟨hbelow, hwin⟩, Or.inl ⟨p, _, rfl, hlabel sign, hbelow⟩⟩
  · intro i sign z hstart hz hnear hready
    have hwin : (A.test i).InWindow G.bounds.threshold z.re := ⟨by linarith, hready⟩
    rw [coupled_value_eq_raw_root G hp i sign hz hwin (hlabel sign),
      coupled_rate_eq_scale_root G hp i sign hz]
    exact G.bounds.side_growth i sign p (prefixCoefficients ell p) [] Q.zeroth z
      ⟨hnear, hwin⟩ (Or.inl ⟨p, _, rfl, hlabel sign, BandRoom.fringe_subset_belowSide _ hnear⟩)
  · intro i a hwa hstart hready
    have hpath : (A.test i).geometry.commonStart < a := by
      have h1 := (A.test i).geometry.path_start
      have h2 := (A.test i).geometry.common_start true p
      have h3 := hstart true p
      linarith
    obtain ⟨u, hu, hsafe⟩ := G.bounds.safe_columns i a hpath hready
    refine ⟨u, hu, fun sign z hz hre hready' => ?_⟩
    have hwin : (A.test i).InWindow G.bounds.threshold z.re :=
      ⟨by linarith [hu.1], hready'⟩
    have hbelow : z ∈ ((A.test i).geometry.room sign p).belowSide :=
      ⟨mem_room_of_mem_coupledDomain_root (A.test i).geometry sign hp hz,
        (coupledDomain_below_outer_side _ hz).le⟩
    rw [coupled_value_eq_raw_root G hp i sign hz hwin (hlabel sign),
      coupled_rate_eq_scale_root G hp i sign hz]
    exact hsafe.growth sign p (prefixCoefficients ell p) [] Q.zeroth z hbelow hre hwin
      (Or.inl ⟨p, _, rfl, hlabel sign, hbelow⟩)

/-- `exists_coupled_raw_growth_root_within` without the value of the backstep. -/
theorem exists_coupled_raw_growth_root (G : CoupledFamily A E p ell)
    (Q : CoupledQuantitativeControl G) (hp : p.val = 0) : Nonempty (CoupledGrowth G) := by
  obtain ⟨g, -⟩ := exists_coupled_raw_growth_root_within G Q hp
  exact ⟨g⟩

end Hilbert16.Separation

#print axioms Hilbert16.Separation.exists_coupled_raw_growth_root
#print axioms Hilbert16.Separation.exists_coupled_raw_growth_root_within
