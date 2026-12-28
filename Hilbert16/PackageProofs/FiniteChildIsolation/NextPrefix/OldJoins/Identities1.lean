import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
import Hilbert16.PackageProofs.FiniteChildIsolation.ActualRequest
import Hilbert16.PackageProofs.FiniteChildIsolation.IsolationEstimate
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction.InnerCollarDefects1
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.PieceValues
import Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Thresholds
import Hilbert16.PackageProofs.FiniteChildIsolation.RegularPieces
/-!
# Retained join identities and bounds

Source: 03-separation.tex:270–294,1065–1116.
-/

noncomputable section
namespace Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
open Filter Hilbert16.Blueprint Hilbert16.Separation
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.Analytic
open Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.InnerProxies.Construction
open scoped Topology
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

theorem formula_eval_sum
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (fs : List (PacketFormula C))
    (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map (fun f => f.eval v x)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simpa only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
      List.map_cons, List.sum_cons] using congrArg (fun y => f.eval v x + y) ih

theorem formula_sum_atoms (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ ∃ g ∈ f :: fs, a ∈ g.atoms
    simp [ih]

theorem normalization_atoms (sign : Bool) (j : Fin m) (ν : Space m) (a : PacketAtom C) :
    a ∈ (PacketFormula.normalization sign j ν).atoms ↔
      ∃ i, a = .logarithm sign j i := by
  simp [PacketFormula.normalization, PacketFormula.atoms, formula_sum_atoms, eq_comm]

theorem formula_normalization_eval (sign : Bool) (j : Fin m) (ν : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).eval v x =
      Complex.exp (∑ i : Fin m, (ν i : ℂ) * Complex.exp (v (.logarithm sign j i) x)) := by
  simp [PacketFormula.normalization, PacketFormula.eval, formula_eval_sum,
    List.map_ofFn, List.sum_ofFn]

theorem jet_nil_of_representative
    {s : ℕ} {g : LiftedFunction Tag s} {D : Set ℂ} {input : ℂ → ComplexSpace s}
    (V_rep : LiftedEvaluation g D input) {z : ℂ} (hz : z ∈ D)
    (r : g.Representative) (hr : input z ∈ g.domain r) (hlift : g.tag r = V_rep.lift) :
    V_rep.jet [] z = g.value r (input z) := by
  obtain ⟨W, r', _, hW, hlift', hlocal⟩ := V_rep.locally_represented z hz
  obtain ⟨hr', hjet⟩ := hlocal z ⟨hW, hz⟩
  exact (hjet []).trans (g.overlap r' r (hlift'.trans hlift.symm) ⟨hr', hr⟩)

theorem coupled_formula_jet_nil {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (evaluation : PacketEvaluation C T) (sign : Bool) (j p : Fin m) (ell : Space m)
    {D : Set ℂ} (V_eval : FormulaEvaluation evaluation (coupledFormula sign j p ell) D)
    (hD : D ⊆ (T.geometry.room sign j).domain) {z : ℂ} (hz : z ∈ D) :
    V_eval.jet [] z = (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
      Complex.exp (∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
        (T.geometry.determination sign j).scale l z) := by
  let rawAtom : PacketAtom C := .raw sign ⟨j.castSucc, prefixCoefficients ell j⟩
  have hraw : rawAtom ∈ (coupledFormula sign j p ell).atoms := by
    simp [rawAtom, coupledFormula, PacketFormula.atoms]
  obtain ⟨W, v, _, hW, hreps, _, hjet⟩ := V_eval.local_formula z hz
  obtain ⟨r_raw, htag_raw, hdomain_raw, heq_raw⟩ := hreps rawAtom hraw
  have hraw_val : v rawAtom (T.input z) =
      (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z := by
    calc
      v rawAtom (T.input z) = rawAtom.function.value r_raw (T.input z) := heq_raw hW
      _ = (rawAtom.evaluation evaluation).jet [] z :=
        (jet_nil_of_representative (rawAtom.evaluation evaluation)
          (V_eval.atom_domains rawAtom hraw hz) r_raw (hdomain_raw hW) htag_raw).symm
      _ = (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z := rfl
  have hlog_val : ∀ l : Fin m, Complex.exp (v (.logarithm sign j l) (T.input z)) =
      (T.geometry.determination sign j).scale l z := by
    intro l
    let logAtom : PacketAtom C := .logarithm sign j l
    have hlog : logAtom ∈ (coupledFormula sign j p ell).atoms := by
      simp only [coupledFormula, PacketFormula.atoms, List.mem_append, normalization_atoms]
      right
      exact ⟨l, rfl⟩
    obtain ⟨r_log, htag_log, hdomain_log, heq_log⟩ := hreps logAtom hlog
    have hrep_val : logAtom.function.value r_log (T.input z) =
        (evaluation.logarithm sign j l).jet [] z := by
      have hdom : z ∈ logAtom.domain evaluation := V_eval.atom_domains logAtom hlog hz
      exact (jet_nil_of_representative (logAtom.evaluation evaluation)
        hdom r_log (hdomain_log hW) htag_log).symm
    have hz_room : z ∈ (T.geometry.room sign j).domain := hD hz
    have heval : v (.logarithm sign j l) (T.input z) =
        (T.geometry.determination sign j).logarithm l z := by
      rw [heq_log hW, hrep_val, evaluation.logarithm_identity sign j l z hz_room]
    rw [heval]
    rfl
  let ν : Space m := fun l => if j ≤ l ∧ l < p then ell l else 0
  have hnorm : (PacketFormula.normalization sign j ν).eval v (T.input z) =
      Complex.exp (∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
        (T.geometry.determination sign j).scale l z) := by
    rw [formula_normalization_eval]
    refine congrArg Complex.exp (Finset.sum_congr rfl fun l _ => ?_)
    rw [hlog_val l]
  calc
    V_eval.jet [] z = (coupledFormula sign j p ell).eval v (T.input z) := hjet []
    _ = v rawAtom (T.input z) * (PacketFormula.normalization sign j ν).eval v (T.input z) := rfl
    _ = (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
        Complex.exp (∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
          (T.geometry.determination sign j).scale l z) := by
      rw [hraw_val, hnorm]

theorem prefixCoefficients_update_of_le {m_dim : ℕ} (ell : Space m_dim) (p : Fin m_dim)
    (a : ℝ) (j : Fin m_dim) (hj : j.val ≤ p.val) :
    prefixCoefficients (Function.update ell p a) j = prefixCoefficients ell j := by
  funext i
  simp only [prefixCoefficients]
  have hne : (⟨i.val, lt_trans i.isLt j.isLt⟩ : Fin m_dim) ≠ p := by
    intro heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have : i.val < p.val := lt_of_lt_of_le i.isLt hj
    omega
  exact Function.update_of_ne hne a ell

theorem sum_level_succ_split {P_path : FreePath F} (sign : Bool) (j p : Fin m)
    (hp : p.val + 1 < m) (ell : Space m) (a : ℝ) (hj : j.val ≤ p.val)
    (geom : AngularGeometry P_path) (z : ℂ) :
    (∑ l : Fin m,
        (((if j ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then Function.update ell p a l else 0 : ℝ)) : ℂ) *
          (geom.determination sign j).scale l z) =
      (∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
        (geom.determination sign j).scale l z) +
        ((a : ℂ) * (geom.determination sign j).scale p z) := by
  have hsplit : ∀ l : Fin m,
      (((if j ≤ l ∧ l < ⟨p.val + 1, hp⟩ then Function.update ell p a l else 0 : ℝ)) : ℂ) =
        (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) +
          (((if l = p then a else 0 : ℝ)) : ℂ) := by
    intro l
    by_cases heq : l = p
    · have hjp : j ≤ l := by rw [heq]; exact hj
      have hlq : l < (⟨p.val + 1, hp⟩ : Fin m) := by
        change l.val < p.val + 1
        have : l.val = p.val := congrArg Fin.val heq
        omega
      have hnotp : ¬ (j ≤ l ∧ l < p) := by
        intro h
        have h1 : l.val < p.val := h.2
        have h2 : l.val = p.val := congrArg Fin.val heq
        omega
      have hup : Function.update ell p a l = a := by
        rw [heq]
        exact Function.update_self p a ell
      rw [if_pos ⟨hjp, hlq⟩, if_neg hnotp, if_pos heq, hup]
      simp
    · have hne : l ≠ p := heq
      rw [if_neg hne, Function.update_of_ne hne]
      have hequiv : (j ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m)) ↔ (j ≤ l ∧ l < p) := by
        constructor
        · rintro ⟨h1, h2⟩
          change l.val < p.val + 1 at h2
          have hvalne : l.val ≠ p.val := fun h => hne (Fin.ext h)
          refine ⟨h1, ?_⟩
          change l.val < p.val
          omega
        · rintro ⟨h1, h2⟩
          change l.val < p.val at h2
          refine ⟨h1, ?_⟩
          change l.val < p.val + 1
          omega
      by_cases hcond : j ≤ l ∧ l < p
      · rw [if_pos (hequiv.mpr hcond), if_pos hcond]
        simp
      · rw [if_neg (fun h => hcond (hequiv.mp h)), if_neg hcond]
        simp
  rw [show (∑ l : Fin m,
      (((if j ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then Function.update ell p a l else 0 : ℝ)) : ℂ) *
        (geom.determination sign j).scale l z) =
      ∑ l : Fin m, ((((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) +
        (((if l = p then a else 0 : ℝ)) : ℂ)) * (geom.determination sign j).scale l z from
    Finset.sum_congr rfl (fun l _ => by rw [hsplit l])]
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single p]
  · simp
  · intro l _ hne
    simp [hne]
  · intro hp_not_mem
    exact absurd (Finset.mem_univ p) hp_not_mem

theorem same_path_input_eq {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (h : SamePacketPath T U) : T.input = U.input := by
  rcases h with ⟨hfree, _, _, _, _, hordinary⟩
  funext z
  funext x
  refine Fin.addCases ?_ ?_ x
  · intro i
    simp only [PacketTest.input, Fin.append_left]
    exact congrFun (congrFun hordinary z) i
  · intro i
    simp only [PacketTest.input, Fin.append_right]
    exact congrArg Complex.exp (congrFun (congrFun hfree z) i)

theorem eval_eq_of_referenceLog {P Q : FreePath F}
    (h : P.referenceLog = Q.referenceLog) (hanchor : P.anchor = Q.anchor)
    (e : RateExpression m) (u : ℝ) :
    e.eval P u = e.eval Q u := by
  induction e generalizing u with
  | constant c => rfl
  | logarithm j => exact congrFun (congrFun h j) u
  | scale j =>
      simp only [RateExpression.eval]
      exact congrArg Real.exp (congrFun (congrFun h j) u)
  | speed j =>
      show deriv (P.referenceLog j) u = deriv (Q.referenceLog j) u
      rw [show P.referenceLog j = Q.referenceLog j from congrFun h j]
  | add a b iha ihb => simp only [RateExpression.eval, iha, ihb]
  | mul a b iha ihb => simp only [RateExpression.eval, iha, ihb]
  | inv a ih => simp only [RateExpression.eval, ih]
  | exp a ih => simp only [RateExpression.eval, ih]
  | log a ih => simp only [RateExpression.eval, ih]
  | sinceAnchor => simp only [RateExpression.eval, hanchor]

theorem ready_iff_of_same_path {R R' : PacketRequest m n k b}
    {T : PacketTest F n b R} {U : PacketTest F n b R'}
    (h : SamePacketPath T U) (H : RateThreshold m) (u : ℝ) :
    H.Ready T.path u ↔ H.Ready U.path u := by
  have href : T.path.referenceLog = U.path.referenceLog := h.2.1
  have hanchor : T.path.anchor = U.path.anchor := h.2.2.2.2.1
  constructor
  · intro hready e he
    rw [← eval_eq_of_referenceLog href hanchor e.1 u]
    exact hready e he
  · intro hready e he
    rw [eval_eq_of_referenceLog href hanchor e.1 u]
    exact hready e he


end Hilbert16.PackageProofs.FiniteChildIsolation.NextPrefix.OldJoins
