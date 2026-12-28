import Hilbert16.Preparation.Statements
import Hilbert16.ScalarSubdivision.Definability
/-! # Definable finite tuples and their inverse images -/

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Preparation

theorem globallySubanalytic_univ (n : ℕ) : GloballySubanalytic (univ : Set (Space n)) := by
  simpa using GloballySubanalytic.polynomial (1 : MvPolynomial (Fin n) ℝ)

theorem globallySubanalytic_forall_fin {n m : ℕ} (S : Fin m → Set (Space n))
    (hS : ∀ j, GloballySubanalytic (S j)) :
    GloballySubanalytic {p | ∀ j, p ∈ S j} := by
  induction m with
  | zero => simpa using globallySubanalytic_univ n
  | succ m ih =>
    have h := (ih (fun j => S j.castSucc) (fun j => hS j.castSucc)).inter (hS (Fin.last m))
    convert h using 1
    ext p
    constructor
    · intro hp
      exact ⟨fun j => hp j.castSucc, hp (Fin.last m)⟩
    · intro hp j
      exact Fin.lastCases hp.2 (fun k => hp.1 k) j

theorem globallySubanalytic_exists_tuple {n m : ℕ} {S : Set (Space (n + m))}
    (hS : GloballySubanalytic S) :
    GloballySubanalytic {p : Space n | ∃ v : Space m, Fin.append p v ∈ S} := by
  induction m with
  | zero =>
    convert hS using 1
    ext p
    simp only [mem_setOf_eq]
    constructor
    · rintro ⟨v, hv⟩
      simpa only [Fin.append_right_nil p v rfl, Fin.cast_refl, Function.comp_id] using hv
    · intro hp
      exact ⟨Fin.elim0, by simpa using hp⟩
  | succ m ih =>
    have h := ih hS.projection
    convert h using 1
    ext p
    constructor
    · rintro ⟨v, hv⟩
      exact ⟨Fin.init v, v (Fin.last m), by
        simpa only [← Fin.append_snoc, Fin.snoc_init_self] using hv⟩
    · rintro ⟨v, t, hvt⟩
      exact ⟨Fin.snoc v t, by simpa only [Fin.append_snoc] using hvt⟩

theorem globallySubanalyticOn_domain {n : ℕ} {B : Set (Space n)} {f : Space n → ℝ}
    (hf : GloballySubanalyticOn B f) : GloballySubanalytic B := by
  have h := hf.projection
  convert h using 1
  ext p
  simp only [mem_setOf_eq, Fin.init_snoc, Fin.snoc_last]
  exact ⟨fun hp => ⟨f p, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩

theorem globallySubanalyticOn_mono {n : ℕ} {B C : Set (Space n)} {f : Space n → ℝ}
    (hf : GloballySubanalyticOn B f) (hC : GloballySubanalytic C) (hCB : C ⊆ B) :
    GloballySubanalyticOn C f := by
  have hbase := hC.polynomialPreimage (fun i => MvPolynomial.X i.castSucc)
  simp only [MvPolynomial.eval_X] at hbase
  unfold GloballySubanalyticOn
  convert hbase.inter hf using 1
  ext q
  simp only [mem_inter_iff, mem_setOf_eq]
  exact ⟨fun h => ⟨h.1, hCB h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem globallySubanalyticOn_polynomial_preimage {n k : ℕ} {B : Set (Space n)}
    {f : Space n → ℝ} (hf : GloballySubanalyticOn B f)
    (ψ : Fin n → MvPolynomial (Fin k) ℝ) :
    GloballySubanalyticOn {p : Space k | (fun i => MvPolynomial.eval p (ψ i)) ∈ B}
      (fun p => f (fun i => MvPolynomial.eval p (ψ i))) := by
  let lift : Fin (n + 1) → MvPolynomial (Fin (k + 1)) ℝ :=
    Fin.snoc (fun i => MvPolynomial.rename Fin.castSucc (ψ i)) (MvPolynomial.X (Fin.last k))
  have h := hf.polynomialPreimage lift
  have heval (q : Space (k + 1)) : (fun i => MvPolynomial.eval q (lift i)) =
      Fin.snoc (fun i => MvPolynomial.eval (Fin.init q) (ψ i)) (q (Fin.last k)) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;>
      simp [lift, MvPolynomial.eval_rename, Function.comp_def] <;> rfl
  unfold GloballySubanalyticOn
  simpa only [heval, mem_setOf_eq, Fin.init_snoc, Fin.snoc_last] using h

/-- A definable relation can be pulled back along any finite tuple of
definable functions without assuming an open parameter domain. -/
theorem globallySubanalytic_tuple_preimage {n m : ℕ} {B : Set (Space n)}
    (hB : GloballySubanalytic B) (f : Fin m → Space n → ℝ)
    (hf : ∀ j, GloballySubanalyticOn B (f j)) {T : Set (Space (n + m))}
    (hT : GloballySubanalytic T) :
    GloballySubanalytic {p : Space n |
      p ∈ B ∧ Fin.append p (fun j => f j p) ∈ T} := by
  have hbase := hB.polynomialPreimage (fun i => MvPolynomial.X (Fin.castAdd m i))
  simp only [MvPolynomial.eval_X] at hbase
  have hgraph (j : Fin m) : GloballySubanalytic {q : Space (n + m) |
      (fun i => q (Fin.castAdd m i)) ∈ B ∧
        q (Fin.natAdd n j) = f j (fun i => q (Fin.castAdd m i))} := by
    let ψ : Fin (n + 1) → MvPolynomial (Fin (n + m)) ℝ :=
      Fin.snoc (fun i => MvPolynomial.X (Fin.castAdd m i)) (MvPolynomial.X (Fin.natAdd n j))
    have h := (hf j).polynomialPreimage ψ
    have heval (q : Space (n + m)) : (fun i => MvPolynomial.eval q (ψ i)) =
        Fin.snoc (fun k => q (Fin.castAdd m k)) (q (Fin.natAdd n j)) := by
      funext i
      exact Fin.lastCases (by simp [ψ]) (fun k => by simp [ψ]) i
    simpa only [heval, mem_setOf_eq, Fin.init_snoc, Fin.snoc_last] using h
  have h := globallySubanalytic_exists_tuple
    (hbase.inter ((globallySubanalytic_forall_fin _ hgraph).inter hT))
  convert h using 1
  ext p
  simp only [mem_setOf_eq, mem_inter_iff, Fin.append_left, Fin.append_right]
  constructor
  · intro hp
    exact ⟨fun j => f j p, hp.1, (fun _ => ⟨hp.1, rfl⟩), hp.2⟩
  · rintro ⟨v, hp, hv, hT⟩
    have heq : v = fun j => f j p := funext (fun j => (hv j).2)
    exact ⟨hp, by simpa only [heq] using hT⟩

#print axioms globallySubanalytic_exists_tuple
#print axioms globallySubanalytic_tuple_preimage

end Hilbert16.ScalarSubdivision
