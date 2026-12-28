import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.CoupledPackets
import Hilbert16.Blueprint.FlagCalculus.Isolation
import Hilbert16.Blueprint.FlagCalculus.IsolationData
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PackageProofs.CoupledGrowth.Top.Raw
/-!
# The next coupling on the real ray

At a real point both couplings are their first band pieces. On the real ray
the band determinations of two states of the same path agree (their
backgrounds equal the real reference background there, and the free
logarithms are the path's), and the raw atoms have the same lifts, so the next
coupled value is the old one times the new normalization `exp (a Z_{p,0})`.
Source: 03-separation.tex:104–112,1104–1111.
-/

noncomputable section

namespace Hilbert16.Separation

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {D : PacketData C} {V : PacketPathSupply C D}

private theorem sum_atoms (fs : List (PacketFormula C)) (a : PacketAtom C) :
    a ∈ (PacketFormula.sum fs).atoms ↔ ∃ f ∈ fs, a ∈ f.atoms := by
  induction fs with
  | nil => simp [PacketFormula.sum, PacketFormula.atoms]
  | cons f fs ih =>
    change a ∈ f.atoms ++ (PacketFormula.sum fs).atoms ↔ ∃ g ∈ f :: fs, a ∈ g.atoms
    simp [ih]

private theorem normalization_atoms (sign : Bool) (j : Fin m) (ν : Space m)
    (a : PacketAtom C) :
    a ∈ (PacketFormula.normalization sign j ν).atoms ↔ ∃ i, a = .logarithm sign j i := by
  simp [PacketFormula.normalization, PacketFormula.atoms, sum_atoms, eq_comm]

private theorem formula_eval_sum (v : PacketAtom C → ComplexSpace (n + k) → ℂ)
    (fs : List (PacketFormula C)) (x : ComplexSpace (n + k)) :
    (PacketFormula.sum fs).eval v x = (fs.map (fun f => f.eval v x)).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    simpa only [PacketFormula.sum, List.foldr_cons, PacketFormula.eval,
      List.map_cons, List.sum_cons] using congrArg (fun y => f.eval v x + y) ih

private theorem normalization_eval (sign : Bool) (j : Fin m) (ν : Space m)
    (v : PacketAtom C → ComplexSpace (n + k) → ℂ) (x : ComplexSpace (n + k)) :
    (PacketFormula.normalization sign j ν).eval v x =
      Complex.exp (∑ i : Fin m, (ν i : ℂ) * Complex.exp (v (.logarithm sign j i) x)) := by
  simp [PacketFormula.normalization, PacketFormula.eval, formula_eval_sum,
    List.map_ofFn, List.sum_ofFn]

private theorem jet_nil_of_representative {s : ℕ} {g : LiftedFunction Tag s}
    {Din : Set ℂ} {input : ℂ → ComplexSpace s}
    (Ev : LiftedEvaluation g Din input) {z : ℂ} (hz : z ∈ Din)
    (r : g.Representative) (hr : input z ∈ g.domain r) (hlift : g.tag r = Ev.lift) :
    Ev.jet [] z = g.value r (input z) := by
  obtain ⟨W, r', _, hW, hlift', hlocal⟩ := Ev.locally_represented z hz
  obtain ⟨hr', hjet⟩ := hlocal z ⟨hW, hz⟩
  exact (hjet []).trans (g.overlap r' r (hlift'.trans hlift.symm) ⟨hr', hr⟩)

private theorem jet_nil_eq_of_lift_eq {s : ℕ} {g : LiftedFunction Tag s}
    {D₁ D₂ : Set ℂ} {input input' : ℂ → ComplexSpace s}
    (Ev : LiftedEvaluation g D₁ input) (Ew : LiftedEvaluation g D₂ input')
    (hlift : Ev.lift = Ew.lift) {z : ℂ} (hz : z ∈ D₁) (hz' : z ∈ D₂)
    (hin : input z = input' z) :
    Ev.jet [] z = Ew.jet [] z := by
  obtain ⟨W₁, r₁, _, hzW₁, htag₁, hloc₁⟩ := Ev.locally_represented z hz
  obtain ⟨W₂, r₂, _, hzW₂, htag₂, hloc₂⟩ := Ew.locally_represented z hz'
  obtain ⟨hx₁, hv₁⟩ := hloc₁ z ⟨hzW₁, hz⟩
  obtain ⟨hx₂, hv₂⟩ := hloc₂ z ⟨hzW₂, hz'⟩
  have hx₂' : input z ∈ g.domain r₂ := by rw [hin]; exact hx₂
  calc
    Ev.jet [] z = g.value r₁ (input z) := hv₁ []
    _ = g.value r₂ (input z) :=
      g.overlap r₁ r₂ (htag₁.trans (hlift.trans htag₂.symm)) ⟨hx₁, hx₂'⟩
    _ = g.value r₂ (input' z) := by rw [hin]
    _ = Ew.jet [] z := (hv₂ []).symm

private theorem coupled_formula_jet_nil_ChildRealIdentity {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (evaluation : PacketEvaluation C T) (sign : Bool) (j p : Fin m) (ell : Space m)
    {D : Set ℂ} (Ev : FormulaEvaluation evaluation (coupledFormula sign j p ell) D)
    (hD : D ⊆ (T.geometry.room sign j).domain) {z : ℂ} (hz : z ∈ D) :
    Ev.jet [] z = (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
      Complex.exp (∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
        (T.geometry.determination sign j).scale l z) := by
  let rawAtom : PacketAtom C := .raw sign ⟨j.castSucc, prefixCoefficients ell j⟩
  have hraw : rawAtom ∈ (coupledFormula sign j p ell).atoms := by
    simp [rawAtom, coupledFormula, PacketFormula.atoms]
  obtain ⟨W, v, _, hW, hreps, _, hjet⟩ := Ev.local_formula z hz
  obtain ⟨r_raw, htag_raw, hdomain_raw, heq_raw⟩ := hreps rawAtom hraw
  have hraw_val : v rawAtom (T.input z) =
      (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z := by
    calc
      v rawAtom (T.input z) = rawAtom.function.value r_raw (T.input z) := heq_raw hW
      _ = (rawAtom.evaluation evaluation).jet [] z :=
        (jet_nil_of_representative (rawAtom.evaluation evaluation)
          (Ev.atom_domains rawAtom hraw hz) r_raw (hdomain_raw hW) htag_raw).symm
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
      have hdom : z ∈ logAtom.domain evaluation := Ev.atom_domains logAtom hlog hz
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
    rw [normalization_eval]
    refine congrArg Complex.exp (Finset.sum_congr rfl fun l _ => ?_)
    rw [hlog_val l]
  calc
    Ev.jet [] z = (coupledFormula sign j p ell).eval v (T.input z) := hjet []
    _ = v rawAtom (T.input z) * (PacketFormula.normalization sign j ν).eval v (T.input z) := rfl
    _ = (evaluation.raw sign ⟨j.castSucc, prefixCoefficients ell j⟩).jet [] z *
        Complex.exp (∑ l : Fin m, (((if j ≤ l ∧ l < p then ell l else 0 : ℝ)) : ℂ) *
          (T.geometry.determination sign j).scale l z) := by
      rw [hraw_val, hnorm]

private theorem mem_room_firstBand {P : FreePath F} (geom : AngularGeometry P)
    (sign : Bool) {q : Fin m} {u : ℝ}
    (hz : (u : ℂ) ∈ coupledDomain geom sign q) :
    (u : ℂ) ∈ (geom.room sign C.firstBand).domain := by
  obtain ⟨j, hj, hzj, _⟩ := hz
  have h1 : (geom.room sign j).start < u := hzj.1
  have h2 : (geom.room sign C.firstBand).start < u := by
    rw [geom.common_start sign C.firstBand]
    rw [← geom.common_start sign j]
    exact h1
  exact geom.root_ray C.firstBand C.firstBand_zero sign u h2

private theorem commonStart_lt_of_mem_coupledDomain {P : FreePath F}
    (geom : AngularGeometry P) (sign : Bool) {q : Fin m} {u : ℝ}
    (hz : (u : ℂ) ∈ coupledDomain geom sign q) :
    geom.commonStart < u := by
  obtain ⟨j, hj, hzj, _⟩ := hz
  have h1 : (geom.room sign j).start < u := hzj.1
  rw [geom.common_start sign j] at h1
  exact h1

private theorem mem_coupledInterior_firstBand {P : FreePath F} (geom : AngularGeometry P)
    (sign : Bool) (q : Fin m) {u : ℝ} (hstart : geom.commonStart < u) :
    (u : ℂ) ∈ coupledInterior geom sign C.firstBand q := by
  have hroomstart : (geom.room sign C.firstBand).start < u := by
    rw [geom.common_start sign C.firstBand]
    exact hstart
  refine ⟨geom.root_ray C.firstBand C.firstBand_zero sign u hroomstart, ?_, ?_⟩
  · intro h
    rw [C.firstBand_zero] at h
    exact absurd h (lt_irrefl 0)
  · intro _
    have hsmall := (geom.room sign C.firstBand).collar_small u hroomstart
    have hsh : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
    rw [hsh]
    have h1 : 0 < (geom.room sign C.firstBand).good u := hsmall.1
    have h2 : (geom.room sign C.firstBand).collarWidth u <
        (geom.room sign C.firstBand).good u / 4 := hsmall.2
    simp only [Complex.ofReal_re]
    linarith

/-- A real point of the first-band room in the window is admitted, below the top of the
first-band collar. -/
private theorem firstBand_real_admitted {R' : PacketRequest m n k b} (T : PacketTest F n b R')
    (H : RateThreshold m) (sign : Bool) {u : ℝ}
    (hroom : (u : ℂ) ∈ (T.geometry.room sign C.firstBand).domain)
    (hwin : T.InWindow H (u : ℂ).re) :
    (u : ℂ) ∈ T.admittedRegion H sign C.firstBand .band ∧
      signedHeight sign (u : ℂ) < (T.geometry.room sign C.firstBand).good (u : ℂ).re +
        (T.geometry.room sign C.firstBand).collarWidth (u : ℂ).re := by
  have hstart := hroom.1
  have hsh : signedHeight sign (u : ℂ) = 0 := by simp [signedHeight]
  have ho := (T.geometry.room sign C.firstBand).ordered (u : ℂ).re hstart
  have hsmall := (T.geometry.room sign C.firstBand).collar_small (u : ℂ).re hstart
  have hc := (T.geometry.room sign C.firstBand).collar_positive (u : ℂ).re hstart
  have hs := (T.geometry.room sign C.firstBand).side_positive (u : ℂ).re hstart
  exact ⟨⟨⟨hroom, hsh.le.trans (by linarith [ho.2.1, hsmall.1])⟩, hwin⟩,
    lt_of_eq_of_lt hsh (by linarith [hsmall.1])⟩

private theorem logarithms_eq_of_geometries {P P' : FreePath F}
    (geom : AngularGeometry P) (geom' : AngularGeometry P') (hfree : P.freeLog = P'.freeLog)
    {sign sign' : Bool} {j j' : Fin m} {z : ℂ}
    (hz : z ∈ (geom.room sign j).domain) (hz' : z ∈ (geom'.room sign' j').domain)
    (hbackground : ∀ l, (geom.determination sign j).background z l =
      (geom'.determination sign' j').background z l) (l : Fin m) :
    (geom.determination sign j).logarithm l z =
      (geom'.determination sign' j').logarithm l z := by
  let Vb := geom.determination sign j
  let Wb := geom'.determination sign' j'
  have hV : z ∈ Vb.domain := geom.domain_inside sign j hz
  have hW : z ∈ Wb.domain := geom'.domain_inside sign' j' hz'
  have h : ∀ d : ℕ, ∀ r : Fin m, m - r.val = d → Vb.logarithm r z = Wb.logarithm r z := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro r hr
      by_cases hfreeNode : r ∈ Set.range F.freeNode
      · obtain ⟨t, rfl⟩ := hfreeNode
        rw [Vb.free_identity z hV t, Wb.free_identity z hW t, hfree]
      · rw [Vb.dependency_identity z hV r hfreeNode,
          Wb.dependency_identity z hW r hfreeNode, hbackground r]
        congr 1
        apply Finset.sum_congr rfl
        intro s _
        by_cases hrs : r < s
        · have hs : m - s.val < d := by
            have := s.isLt
            change r.val < s.val at hrs
            omega
          rw [ih (m - s.val) hs s rfl]
        · simp only [F.triangular r s (le_of_not_gt hrs), Complex.ofReal_zero, zero_mul]
  exact h (m - l.val) l rfl

private theorem realTaylor_zero (N : ℕ) (f : ℝ → ℂ) (u : ℝ) :
    realTaylor N f u 0 = f u := by
  unfold realTaylor realJet
  rw [Finset.sum_eq_single 0]
  · simp
  · intro h _ hh
    rw [Complex.ofReal_zero, mul_zero, zero_pow hh, zero_div, zero_mul]
  · intro h0
    simp at h0

private theorem background_eq_reference {R : PacketRequest m n k b} {ι : Type}
    (A : ControlledPacketTests F b R ι) (i : ι) (sign : Bool) (j : Fin m)
    {u : ℝ} (hz : (u : ℂ) ∈ ((A.test i).geometry.room sign j).domain) (l : Fin m) :
    ((A.test i).geometry.determination sign j).background (u : ℂ) l =
      (((A.test i).path.referenceBackground u l : ℝ) : ℂ) := by
  have hdom : (u : ℂ) ∈ (A.backgroundControl i sign j l).domain :=
    A.background_domain i sign j l ⟨hz, (A.test i).cut_le_re_of_mem_room hz⟩
  have hdom' : (u : ℂ) + Complex.I * (0 : ℝ) ∈ (A.backgroundControl i sign j l).domain := by
    simpa using hdom
  have hcmp := (A.backgroundControl i sign j l).comparison 0 (Nat.zero_le _) u 0 hdom'
  have hleft : realJet 0
      (fun w => (A.backgroundControl i sign j l).value ((u : ℂ) + Complex.I * w)) 0 =
      (A.backgroundControl i sign j l).value (u : ℂ) := by
    simp [realJet]
  have hright : realJet 0
      (realTaylor R.taylorOrder (A.backgroundControl i sign j l).reference u) 0 =
      (((A.test i).path.referenceBackground u l : ℝ) : ℂ) := by
    simp only [realJet, Function.iterate_zero, id_eq]
    rw [realTaylor_zero, A.background_reference i sign j l u]
  rw [hleft, hright] at hcmp
  have hpow : (0 : ℝ) ^ (R.taylorOrder + 1 - 0) = 0 := by
    rw [Nat.sub_zero]
    exact zero_pow (Nat.succ_ne_zero _)
  rw [abs_zero, hpow, mul_zero] at hcmp
  have hnorm : ‖(A.backgroundControl i sign j l).value (u : ℂ) -
      (((A.test i).path.referenceBackground u l : ℝ) : ℂ)‖ = 0 :=
    le_antisymm hcmp (norm_nonneg _)
  have hval : (A.backgroundControl i sign j l).value (u : ℂ) =
      (((A.test i).path.referenceBackground u l : ℝ) : ℂ) :=
    sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  calc
    ((A.test i).geometry.determination sign j).background (u : ℂ) l
        = (A.backgroundControl i sign j l).value (u : ℂ) :=
      ((A.background_value i sign j l) hz).symm
    _ = (((A.test i).path.referenceBackground u l : ℝ) : ℂ) := hval


private theorem child_coefficients_sum {ell : Space m} {a : ℝ} {p : Fin m}
    {hp : p.val + 1 < m} (s : Fin m → ℂ) :
    ∑ l : Fin m, (((if C.firstBand ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then
        Function.update ell p a l else 0) : ℝ) : ℂ) * s l
      = (∑ l : Fin m, (((if C.firstBand ≤ l ∧ l < p then ell l else 0) : ℝ) : ℂ) * s l)
        + (a : ℂ) * s p := by
  have hle : C.firstBand ≤ p := by
    rw [Fin.le_iff_val_le_val, C.firstBand_zero]
    exact Nat.zero_le _
  have hltp : p < (⟨p.val + 1, hp⟩ : Fin m) := by
    rw [Fin.lt_def]
    simp
  have hmem : p ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ p
  rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin m))
        (fun l => (((if C.firstBand ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then
          Function.update ell p a l else 0) : ℝ) : ℂ) * s l) hmem]
  rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin m))
        (fun l => (((if C.firstBand ≤ l ∧ l < p then ell l else 0) : ℝ) : ℂ) * s l) hmem]
  have herase : ∑ x ∈ Finset.univ.erase p,
      (((if C.firstBand ≤ x ∧ x < (⟨p.val + 1, hp⟩ : Fin m) then
        Function.update ell p a x else 0) : ℝ) : ℂ) * s x
      = ∑ x ∈ Finset.univ.erase p,
        (((if C.firstBand ≤ x ∧ x < p then ell x else 0) : ℝ) : ℂ) * s x := by
    apply Finset.sum_congr rfl
    intro l hl
    have hne : l ≠ p := Finset.ne_of_mem_erase hl
    have hcoef : ((if C.firstBand ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then
        Function.update ell p a l else 0) : ℝ) =
        ((if C.firstBand ≤ l ∧ l < p then ell l else 0) : ℝ) := by
      by_cases hlp : l < p
      · have hlt : l < (⟨p.val + 1, hp⟩ : Fin m) := by
          rw [Fin.lt_def] at hlp ⊢
          show l.val < p.val + 1
          omega
        have hupd : Function.update ell p a l = ell l :=
          Function.update_of_ne hne a ell
        by_cases hfb : C.firstBand ≤ l
        · rw [ite_eq_left ⟨hfb, hlt⟩, ite_eq_left ⟨hfb, hlp⟩, hupd]
        · rw [ite_eq_right (fun h => hfb h.1), ite_eq_right (fun h => hfb h.1)]
      · have hgt : p < l := lt_of_le_of_ne (le_of_not_gt hlp) (Ne.symm hne)
        have hlt : ¬ l < (⟨p.val + 1, hp⟩ : Fin m) := by
          rw [Fin.lt_def] at hgt ⊢
          show ¬ l.val < p.val + 1
          omega
        rw [ite_eq_right (fun h => hlt h.2), ite_eq_right (fun h => hlp h.2)]
    rw [hcoef]
  have hcp2 : ((if C.firstBand ≤ p ∧ p < (⟨p.val + 1, hp⟩ : Fin m) then
      Function.update ell p a p else 0) : ℝ) = a := by
    rw [ite_eq_left ⟨hle, hltp⟩, Function.update_self]
  have hcp1 : ((if C.firstBand ≤ p ∧ p < p then ell p else 0) : ℝ) = 0 := by
    rw [ite_eq_right (fun h => lt_irrefl p h.2)]
  rw [herase, hcp2, hcp1]
  simp

theorem child_real_identity {p : Fin m} {ell : Space m}
    (G : SelectedCoupledPrefix V p ell) (a : ℝ) (hp : p.val + 1 < m)
    (next : SelectedCoupledPrefix V ⟨p.val + 1, hp⟩ (Function.update ell p a))
    (hpath : SamePacketPath G.test next.test)
    (hlifts : (next.evaluation ()).lift = (G.evaluation ()).lift) :
    ∀ sign (u : ℝ), (u : ℂ) ∈ coupledDomain G.test.geometry sign p →
      (u : ℂ) ∈ coupledDomain next.test.geometry sign ⟨p.val + 1, hp⟩ →
      G.test.InWindow G.coupled.bounds.threshold u →
      next.test.InWindow next.coupled.bounds.threshold u →
      (next.coupled.packet () sign).value u = (G.coupled.packet () sign).value u *
        Complex.exp ((a : ℂ) * (G.test.geometry.determination sign C.firstBand).scale p u) := by
  intro sign u hu1 hu2 hwin1 hwin2
  have hle1 : C.firstBand ≤ p := by
    rw [Fin.le_iff_val_le_val, C.firstBand_zero]
    exact Nat.zero_le _
  have hle2 : C.firstBand ≤ (⟨p.val + 1, hp⟩ : Fin m) := by
    rw [Fin.le_iff_val_le_val, C.firstBand_zero]
    exact Nat.zero_le _
  have hs1 : G.test.geometry.commonStart < u :=
    commonStart_lt_of_mem_coupledDomain G.test.geometry sign hu1
  have hs2 : next.test.geometry.commonStart < u :=
    commonStart_lt_of_mem_coupledDomain next.test.geometry sign hu2
  have hint1 : (u : ℂ) ∈ coupledInterior G.test.geometry sign C.firstBand p :=
    mem_coupledInterior_firstBand G.test.geometry sign p hs1
  have hint2 : (u : ℂ) ∈ coupledInterior next.test.geometry sign C.firstBand (⟨p.val + 1, hp⟩ : Fin m) :=
    mem_coupledInterior_firstBand next.test.geometry sign (⟨p.val + 1, hp⟩ : Fin m) hs2
  have hroom1 : (u : ℂ) ∈ (G.test.geometry.room sign C.firstBand).domain := hint1.1
  have hroom2 : (u : ℂ) ∈ (next.test.geometry.room sign C.firstBand).domain := hint2.1
  have hval1 : (G.coupled.packet () sign).value (u : ℂ) =
      ((G.coupled.packet () sign).piece C.firstBand hle1).jet [] (u : ℂ) :=
    (G.coupled.packet () sign).interior_identity C.firstBand hle1 (u : ℂ) hint1 hu1 hwin1
  have hval2 : (next.coupled.packet () sign).value (u : ℂ) =
      ((next.coupled.packet () sign).piece C.firstBand hle2).jet [] (u : ℂ) :=
    (next.coupled.packet () sign).interior_identity C.firstBand hle2 (u : ℂ) hint2 hu2 hwin2
  obtain ⟨hadm1, htop1⟩ :=
    firstBand_real_admitted G.test G.coupled.bounds.threshold sign hroom1 hwin1
  obtain ⟨hadm2, htop2⟩ :=
    firstBand_real_admitted next.test next.coupled.bounds.threshold sign hroom2 hwin2
  have hD1 : (u : ℂ) ∈ (G.test.geometry.room sign C.firstBand).domain ∩
      (G.evaluation ()).domain sign
        (⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ : PacketLabel m) :=
    ⟨hroom1, (G.coupled.packet () sign).piece_domain C.firstBand hle1 u hadm1 (fun _ => htop1)⟩
  have hD2 : (u : ℂ) ∈ (next.test.geometry.room sign C.firstBand).domain ∩
      (next.evaluation ()).domain sign
        (⟨C.firstBand.castSucc, prefixCoefficients (Function.update ell p a) C.firstBand⟩ :
          PacketLabel m) :=
    ⟨hroom2, (next.coupled.packet () sign).piece_domain C.firstBand hle2 u hadm2
      (fun _ => htop2)⟩
  have hpiece1 := coupled_formula_jet_nil_ChildRealIdentity (G.evaluation ()) sign C.firstBand p ell
      ((G.coupled.packet () sign).piece C.firstBand hle1) Set.inter_subset_left hD1
  have hpiece2 := coupled_formula_jet_nil_ChildRealIdentity (next.evaluation ()) sign C.firstBand (⟨p.val + 1, hp⟩ : Fin m)
      (Function.update ell p a) ((next.coupled.packet () sign).piece C.firstBand hle2)
      Set.inter_subset_left hD2
  have hlabel : (⟨C.firstBand.castSucc,
        prefixCoefficients (Function.update ell p a) C.firstBand⟩ : PacketLabel m) =
      (⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ : PacketLabel m) := by
    apply Sigma.ext (by rfl)
    apply heq_of_eq
    funext i
    exact absurd i.isLt (by
      change ¬ i.val < C.firstBand.val
      rw [C.firstBand_zero]
      exact Nat.not_lt_zero i.val)
  have hrawAtom1 : (PacketAtom.raw sign
      (⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ : PacketLabel m) : PacketAtom C) ∈
      (coupledFormula sign C.firstBand p ell).atoms := by
    simp [coupledFormula, PacketFormula.atoms]
  have hrawAtom2 : (PacketAtom.raw sign
      (⟨C.firstBand.castSucc, prefixCoefficients (Function.update ell p a) C.firstBand⟩ :
        PacketLabel m) : PacketAtom C) ∈
      (coupledFormula sign C.firstBand (⟨p.val + 1, hp⟩ : Fin m) (Function.update ell p a)).atoms := by
    simp [coupledFormula, PacketFormula.atoms]
  have hdom1 : (u : ℂ) ∈ (G.evaluation ()).domain sign
      (⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ : PacketLabel m) :=
    ((G.coupled.packet () sign).piece C.firstBand hle1).atom_domains _ hrawAtom1 hD1
  have hdom2 : (u : ℂ) ∈ (next.evaluation ()).domain sign
      (⟨C.firstBand.castSucc, prefixCoefficients (Function.update ell p a) C.firstBand⟩ :
        PacketLabel m) :=
    ((next.coupled.packet () sign).piece C.firstBand hle2).atom_domains _ hrawAtom2 hD2
  have hdom2' : (u : ℂ) ∈ (next.evaluation ()).domain sign
      (⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ : PacketLabel m) := by
    rw [← hlabel]
    exact hdom2
  have hin : G.test.input (u : ℂ) = next.test.input (u : ℂ) := by
    simp only [PacketTest.input, hpath.1, hpath.2.2.2.2.2]
  have hraw : ((next.evaluation ()).raw sign (⟨C.firstBand.castSucc,
        prefixCoefficients (Function.update ell p a) C.firstBand⟩ : PacketLabel m)).jet [] (u : ℂ) =
      ((G.evaluation ()).raw sign (⟨C.firstBand.castSucc,
        prefixCoefficients ell C.firstBand⟩ : PacketLabel m)).jet [] (u : ℂ) := by
    rw [hlabel]
    have hl1 : ((G.evaluation ()).raw sign
        (⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ : PacketLabel m)).lift =
        (G.evaluation ()).lift sign C.firstBand :=
      (G.evaluation ()).raw_lift sign C.firstBand (prefixCoefficients ell C.firstBand)
    have hl2 : ((next.evaluation ()).raw sign
        (⟨C.firstBand.castSucc, prefixCoefficients ell C.firstBand⟩ : PacketLabel m)).lift =
        (next.evaluation ()).lift sign C.firstBand :=
      (next.evaluation ()).raw_lift sign C.firstBand (prefixCoefficients ell C.firstBand)
    have hl3 : (next.evaluation ()).lift sign C.firstBand =
        (G.evaluation ()).lift sign C.firstBand := by
      rw [hlifts]
    exact (jet_nil_eq_of_lift_eq ((G.evaluation ()).raw sign _)
      ((next.evaluation ()).raw sign _) (hl1.trans (hl3.symm.trans hl2.symm)) hdom1 hdom2' hin).symm
  have hlog : ∀ l : Fin m,
      (next.test.geometry.determination sign C.firstBand).logarithm l (u : ℂ) =
        (G.test.geometry.determination sign C.firstBand).logarithm l (u : ℂ) := by
    intro l
    have h := logarithms_eq_of_geometries G.test.geometry next.test.geometry hpath.1
      (sign := sign) (sign' := sign) (j := C.firstBand) (j' := C.firstBand)
      hroom1 hroom2 ?_ l
    · exact h.symm
    · intro i
      rw [background_eq_reference G.family () sign C.firstBand hroom1 i,
        background_eq_reference next.family () sign C.firstBand hroom2 i, hpath.2.2.1]
  have hscale : ∀ l : Fin m,
      (next.test.geometry.determination sign C.firstBand).scale l (u : ℂ) =
        (G.test.geometry.determination sign C.firstBand).scale l (u : ℂ) := by
    intro l
    simp only [BandDetermination.scale, hlog l]
  have hsum : ∑ l : Fin m, (((if C.firstBand ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then
        Function.update ell p a l else 0) : ℝ) : ℂ) *
          (next.test.geometry.determination sign C.firstBand).scale l (u : ℂ)
      = (∑ l : Fin m, (((if C.firstBand ≤ l ∧ l < p then ell l else 0) : ℝ) : ℂ) *
          (G.test.geometry.determination sign C.firstBand).scale l (u : ℂ))
        + (a : ℂ) * (G.test.geometry.determination sign C.firstBand).scale p (u : ℂ) := by
    have h1 : ∑ l : Fin m, (((if C.firstBand ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then
          Function.update ell p a l else 0) : ℝ) : ℂ) *
            (next.test.geometry.determination sign C.firstBand).scale l (u : ℂ)
        = ∑ l : Fin m, (((if C.firstBand ≤ l ∧ l < (⟨p.val + 1, hp⟩ : Fin m) then
            Function.update ell p a l else 0) : ℝ) : ℂ) *
              (G.test.geometry.determination sign C.firstBand).scale l (u : ℂ) := by
      exact Finset.sum_congr rfl fun l _ => by rw [hscale l]
    exact h1.trans (child_coefficients_sum (ell := ell) (a := a) (p := p) (hp := hp)
      (fun l => (G.test.geometry.determination sign C.firstBand).scale l (u : ℂ)))
  rw [hval2, hpiece2, hval1, hpiece1, hraw, hsum, Complex.exp_add]
  ring



end Hilbert16.Separation
