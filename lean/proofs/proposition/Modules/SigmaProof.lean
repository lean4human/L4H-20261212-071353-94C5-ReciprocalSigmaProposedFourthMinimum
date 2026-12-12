import Mathlib

open scoped BigOperators
open ArithmeticFunction

namespace ReciprocalSigma

def recip : ArithmeticFunction ℚ := ⟨fun n => 1 / (ArithmeticFunction.sigma 1 n : ℚ), by simp⟩

theorem recip_mult : recip.IsMultiplicative := by
  constructor
  · simp [recip]
  · intro m n h
    change 1 / (ArithmeticFunction.sigma 1 (m * n) : ℚ) =
      1 / (ArithmeticFunction.sigma 1 m : ℚ) * (1 / (ArithmeticFunction.sigma 1 n : ℚ))
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul]
    rw [one_div_mul_one_div]

def sigmaSum (n : ℕ) : ℚ :=
  n.divisors.sum (fun d => 1 / (ArithmeticFunction.sigma 1 d : ℚ))

theorem sigmaSum_is_mult :
    (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℚ) * recip).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.natCast.mul recip_mult

theorem zeta_recip_apply (n : ℕ) :
    (((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℚ) * recip) n =
      sigmaSum n :=
  ArithmeticFunction.coe_zeta_mul_apply

theorem sigmaSum_mul {m n : ℕ} (h : m.Coprime n) :
    sigmaSum (m * n) = sigmaSum m * sigmaSum n := by
  simpa only [zeta_recip_apply] using sigmaSum_is_mult.map_mul_of_coprime h

def geom (p k : ℕ) : ℕ := ∑ i ∈ Finset.range (k + 1), p ^ i

def localTotal (p k : ℕ) : ℚ := ∑ i ∈ Finset.range (k + 1), 1 / (geom p i : ℚ)

theorem sigmaSum_prime_pow {p k : ℕ} (hp : p.Prime) :
    sigmaSum (p ^ k) = localTotal p k := by
  unfold sigmaSum localTotal
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp [geom, ArithmeticFunction.sigma_one_apply_prime_pow hp]

theorem geom_pos (p k : ℕ) : 0 < geom p k := by
  unfold geom
  have h : p ^ (0 : ℕ) ≤ ∑ i ∈ Finset.range (k + 1), p ^ i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos k))
  simp only [pow_zero] at h
  omega

theorem localTotal_nonneg (p k : ℕ) : 0 ≤ localTotal p k := by
  unfold localTotal
  positivity

theorem localTotal_prime_order {p q k : ℕ} (hpq : p ≤ q) :
    localTotal q k ≤ localTotal p k := by
  apply Finset.sum_le_sum
  intro i hi
  have hle : geom p i ≤ geom q i := by
    apply Finset.sum_le_sum
    intro j hj
    exact Nat.pow_le_pow_left hpq _
  exact one_div_le_one_div_of_le (by exact_mod_cast geom_pos p i) (by exact_mod_cast hle)

theorem sigmaSum_factored {n : ℕ} (hn : n ≠ 0) :
    sigmaSum n = ∏ p ∈ n.primeFactors, localTotal p (n.factorization p) := by
  rw [← zeta_recip_apply, sigmaSum_is_mult.multiplicative_factorization _ hn]
  apply Finset.prod_congr rfl
  intro p hp
  change (_ : ArithmeticFunction ℚ) _ = _
  rw [zeta_recip_apply, sigmaSum_prime_pow (Nat.prime_of_mem_primeFactors hp)]

end ReciprocalSigma

namespace ReciprocalSigma

theorem sigmaSum_nonneg (n : ℕ) : 0 ≤ sigmaSum n := by
  unfold sigmaSum
  positivity

theorem replace_missing_prime {n p q : ℕ} (hn : 0 < n) (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpn : ¬ p ∣ n) (hqn : q ∣ n) :
    ∃ m, 0 < m ∧ m < n ∧ sigmaSum n ≤ sigmaSum m := by
  let e := n.factorization q
  have he : 0 < e := hq.factorization_pos_of_dvd hn.ne' hqn
  have hpow : q ^ e ∣ n := (hq.pow_dvd_iff_le_factorization hn.ne').mpr le_rfl
  obtain ⟨a, hna⟩ := hpow
  have ha : 0 < a := by
    by_contra! ha
    simp [Nat.eq_zero_of_le_zero ha] at hna
    omega
  have hqa : ¬ q ∣ a := by
    rintro ⟨b, hb⟩
    have h : q ^ (e + 1) ∣ n := ⟨b, by rw [hna, hb, pow_succ, mul_assoc]⟩
    have hbad : e + 1 ≤ e := (hq.pow_dvd_iff_le_factorization hn.ne').mp h
    omega
  have hpa : ¬ p ∣ a := by
    intro h
    exact hpn (h.trans ⟨q ^ e, by simpa [Nat.mul_comm] using hna⟩)
  have hcp := (hp.coprime_iff_not_dvd.mpr hpa).pow_left e
  have hcq := (hq.coprime_iff_not_dvd.mpr hqa).pow_left e
  refine ⟨p ^ e * a, Nat.mul_pos (Nat.pow_pos hp.pos) ha, ?_, ?_⟩
  · rw [hna]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hpq he.ne') ha
  · rw [hna, sigmaSum_mul hcq, sigmaSum_mul hcp, sigmaSum_prime_pow hp, sigmaSum_prime_pow hq]
    exact mul_le_mul_of_nonneg_right (localTotal_prime_order hpq.le) (sigmaSum_nonneg a)

theorem least_prime_support_initial {n : ℕ} (hn : 0 < n) {c : ℚ}
    (h : c ≤ sigmaSum n) (least : ∀ m, 0 < m → m < n → sigmaSum m < c) :
    ∀ {p q : ℕ}, p.Prime → q.Prime → p < q → q ∣ n → p ∣ n := by
  intro p q hp hq hpq hqn
  by_contra hpn
  obtain ⟨m, hm, hmn, hval⟩ := replace_missing_prime hn hp hq hpq hpn hqn
  exact (not_lt_of_ge (h.trans hval)) (least m hm hmn)

end ReciprocalSigma

namespace ReciprocalSigma

def fourthCandidate : ℕ := 4658179125600

theorem fourthCandidate_exact : sigmaSum fourthCandidate = 2892231281 / 719953920 := by
  rw [show fourthCandidate = ((2 : ℕ) ^ 5 * ((3 : ℕ) ^ 3 * ((5 : ℕ) ^ 2 * ((7 : ℕ) ^ 1 * ((11 : ℕ) ^ 1 * ((13 : ℕ) ^ 1 * ((17 : ℕ) ^ 1 * ((19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1)))))))))) from rfl]
  rw [sigmaSum_mul (m := (2 : ℕ) ^ 5) (n := (3 : ℕ) ^ 3 * ((5 : ℕ) ^ 2 * ((7 : ℕ) ^ 1 * ((11 : ℕ) ^ 1 * ((13 : ℕ) ^ 1 * ((17 : ℕ) ^ 1 * ((19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1))))))))) (by decide)]
  rw [sigmaSum_prime_pow (p := 2) (k := 5) (by decide)]
  rw [sigmaSum_mul (m := (3 : ℕ) ^ 3) (n := (5 : ℕ) ^ 2 * ((7 : ℕ) ^ 1 * ((11 : ℕ) ^ 1 * ((13 : ℕ) ^ 1 * ((17 : ℕ) ^ 1 * ((19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1)))))))) (by decide)]
  rw [sigmaSum_prime_pow (p := 3) (k := 3) (by decide)]
  rw [sigmaSum_mul (m := (5 : ℕ) ^ 2) (n := (7 : ℕ) ^ 1 * ((11 : ℕ) ^ 1 * ((13 : ℕ) ^ 1 * ((17 : ℕ) ^ 1 * ((19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1))))))) (by decide)]
  rw [sigmaSum_prime_pow (p := 5) (k := 2) (by decide)]
  rw [sigmaSum_mul (m := (7 : ℕ) ^ 1) (n := (11 : ℕ) ^ 1 * ((13 : ℕ) ^ 1 * ((17 : ℕ) ^ 1 * ((19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1)))))) (by decide)]
  rw [sigmaSum_prime_pow (p := 7) (k := 1) (by decide)]
  rw [sigmaSum_mul (m := (11 : ℕ) ^ 1) (n := (13 : ℕ) ^ 1 * ((17 : ℕ) ^ 1 * ((19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1))))) (by decide)]
  rw [sigmaSum_prime_pow (p := 11) (k := 1) (by decide)]
  rw [sigmaSum_mul (m := (13 : ℕ) ^ 1) (n := (17 : ℕ) ^ 1 * ((19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1)))) (by decide)]
  rw [sigmaSum_prime_pow (p := 13) (k := 1) (by decide)]
  rw [sigmaSum_mul (m := (17 : ℕ) ^ 1) (n := (19 : ℕ) ^ 1 * ((23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1))) (by decide)]
  rw [sigmaSum_prime_pow (p := 17) (k := 1) (by decide)]
  rw [sigmaSum_mul (m := (19 : ℕ) ^ 1) (n := (23 : ℕ) ^ 1 * ((29 : ℕ) ^ 1)) (by decide)]
  rw [sigmaSum_prime_pow (p := 19) (k := 1) (by decide)]
  rw [sigmaSum_mul (m := (23 : ℕ) ^ 1) (n := (29 : ℕ) ^ 1) (by decide)]
  rw [sigmaSum_prime_pow (p := 23) (k := 1) (by decide)]
  rw [sigmaSum_prime_pow (p := 29) (k := 1) (by decide)]
  decide +kernel

theorem fourthCandidate_mem : 0 < fourthCandidate ∧ Int.floor (sigmaSum fourthCandidate) = 4 := by
  refine ⟨by decide, ?_⟩
  rw [fourthCandidate_exact]
  apply Int.floor_eq_iff.mpr
  norm_num

end ReciprocalSigma

open scoped BigOperators

namespace ReciprocalSigma

def powerMass : List ℕ → List ℕ → ℕ
  | p :: ps, e :: es => p ^ e * powerMass ps es
  | _, _ => 1

def factorTotal : List ℕ → List ℕ → ℚ
  | p :: ps, e :: es => localTotal p e * factorTotal ps es
  | _, _ => 1

def fits : List ℕ → List ℕ → Prop
  | _, [] => True
  | _ :: ps, e :: es => 0 < e ∧ fits ps es
  | [], _ :: _ => False

theorem powerMass_pos {ps es : List ℕ} (hp : ∀ p ∈ ps, 2 ≤ p) : 0 < powerMass ps es := by
  induction ps generalizing es with
  | nil => cases es <;> simp [powerMass]
  | cons p ps ih =>
    cases es with
    | nil => simp [powerMass]
    | cons e es =>
      have h := hp p (by simp)
      exact Nat.mul_pos (Nat.pow_pos (by omega)) (ih (fun q hq => hp q (by simp [hq])))

theorem geom_ge_last (p k : ℕ) : p ^ k ≤ geom p k := by
  unfold geom
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self _))

theorem localTotal_bound {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    localTotal p e ≤ (p : ℚ) / (p - 1) := by
  let r : ℚ := 1 / (p : ℚ)
  have hpos : 0 < (p : ℚ) := by exact_mod_cast (by omega : 0 < p)
  have hgt : 1 < (p : ℚ) := by exact_mod_cast (by omega : 1 < p)
  have hr0 : 0 ≤ r := (one_div_pos.mpr hpos).le
  have hr1 : r < 1 := (div_lt_iff₀ hpos).2 (by linarith)
  have hden : 0 < 1 - r := by linarith
  calc
    localTotal p e ≤ ∑ i ∈ Finset.range (e + 1), r ^ i := by
      unfold localTotal
      apply Finset.sum_le_sum
      intro i hi
      rw [div_pow, one_pow]
      exact one_div_le_one_div_of_le (pow_pos hpos _) (by exact_mod_cast geom_ge_last p i)
    _ ≤ 1 / (1 - r) := by
      have hs : (∑ i ∈ Finset.range (e + 1), r ^ i) * (1 - r) = 1 - r ^ (e + 1) := by
        induction e with
        | zero => simp
        | succ e ih =>
          rw [Finset.sum_range_succ, add_mul, ih, pow_succ]
          ring
      apply (le_div_iff₀ hden).mpr
      rw [hs]
      linarith [pow_nonneg hr0 (e + 1)]
    _ = _ := by
      dsimp [r]
      field_simp

def optimistic : List ℕ → ℕ → ℚ
  | [], _ => 1
  | p :: ps, budget => if p ≤ budget then (p : ℚ) / (p - 1) * optimistic ps (budget / p) else 1

theorem optimistic_ge_one {ps : List ℕ} (hp : ∀ p ∈ ps, 2 ≤ p) (budget : ℕ) :
    1 ≤ optimistic ps budget := by
  induction ps generalizing budget with
  | nil => simp [optimistic]
  | cons p ps ih =>
    have h := hp p (by simp)
    have h' : 1 < (p : ℚ) := by exact_mod_cast (by omega : 1 < p)
    have hc : 1 ≤ (p : ℚ) / (p - 1) := (le_div_iff₀ (by linarith)).2 (by linarith)
    rw [optimistic]
    split
    · have hTail := ih (fun q hq => hp q (by simp [hq])) (budget / p)
      nlinarith
    · rfl

theorem optimistic_sound {ps es : List ℕ} {budget : ℕ}
    (hp : ∀ p ∈ ps, 2 ≤ p) (hf : fits ps es) (hm : powerMass ps es ≤ budget) :
    factorTotal ps es ≤ optimistic ps budget := by
  induction ps generalizing es budget with
  | nil =>
    cases es with
    | nil => simp [factorTotal, optimistic]
    | cons => exact False.elim hf
  | cons p ps ih =>
    cases es with
    | nil => exact optimistic_ge_one hp budget
    | cons e es =>
      obtain ⟨he, ht⟩ := hf
      have hp2 := hp p (by simp)
      have hp0 : 0 < p := by omega
      have hTailPrimes : ∀ q ∈ ps, 2 ≤ q := fun q hq => hp q (by simp [hq])
      have ht0 := powerMass_pos (es := es) hTailPrimes
      have hp_pow : p ≤ p ^ e := Nat.le_self_pow he.ne' p
      have hMul : p * powerMass ps es ≤ budget :=
        (Nat.mul_le_mul_right _ hp_pow).trans hm
      have hpB : p ≤ budget := by
        have hpa : p * 1 ≤ p * powerMass ps es := Nat.mul_le_mul_left _ (by omega)
        simpa using hpa.trans hMul
      have hMass : powerMass ps es ≤ budget / p :=
        (Nat.le_div_iff_mul_le hp0).2 (by simpa [Nat.mul_comm] using hMul)
      simp only [optimistic, hpB, ↓reduceIte]
      calc
        _ ≤ localTotal p e * optimistic ps (budget / p) :=
          mul_le_mul_of_nonneg_left (ih hTailPrimes ht hMass) (localTotal_nonneg p e)
        _ ≤ _ := mul_le_mul_of_nonneg_right (localTotal_bound hp2 e)
          (zero_le_one.trans (optimistic_ge_one hTailPrimes _))

def scan : List ℕ → ℕ → ℚ → Bool
  | [], _, value => decide (value < 4)
  | p :: ps, budget, value =>
    if value * optimistic (p :: ps) budget < 4 then true
    else decide (value < 4) &&
      (List.range (Nat.log p budget)).all
        (fun k => scan ps (budget / p ^ (k + 1)) (value * localTotal p (k + 1)))

theorem scan_sound {ps es : List ℕ} {budget : ℕ} {value : ℚ}
    (hp : ∀ p ∈ ps, 2 ≤ p) (hf : fits ps es) (hm : powerMass ps es ≤ budget)
    (hv : 0 ≤ value) (hscan : scan ps budget value = true) : value * factorTotal ps es < 4 := by
  induction ps generalizing es budget value with
  | nil =>
    cases es with
    | nil => simpa [scan, factorTotal] using hscan
    | cons => exact False.elim hf
  | cons p ps ih =>
    rw [scan] at hscan
    split at hscan
    · rename_i h
      exact (mul_le_mul_of_nonneg_left (optimistic_sound hp hf hm) hv).trans_lt h
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hscan
      rcases hscan with ⟨hvalue, hall⟩
      cases es with
      | nil => simpa [factorTotal] using hvalue
      | cons e es =>
        obtain ⟨he, ht⟩ := hf
        have hp1 : 1 < p := hp p (by simp)
        have htail : ∀ q ∈ ps, 2 ≤ q := fun q hq => hp q (by simp [hq])
        have hpos := powerMass_pos (es := es) htail
        have hpow : p ^ e ≤ budget := by
          have hd : p ^ e * 1 ≤ p ^ e * powerMass ps es := Nat.mul_le_mul_left _ (by omega)
          simpa using hd.trans hm
        have hlog := Nat.le_log_of_pow_le hp1 hpow
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
        have hk : k ∈ List.range (Nat.log p budget) := List.mem_range.mpr (by omega)
        have hcase := List.all_eq_true.mp hall k hk
        have hMass : powerMass ps es ≤ budget / p ^ (k + 1) :=
          (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).2 (by simpa [Nat.mul_comm, powerMass] using hm)
        have h := ih htail ht hMass (mul_nonneg hv (localTotal_nonneg p _)) hcase
        simpa only [factorTotal, mul_assoc] using h

def smallPrimes : List ℕ := [2,3,5,7,11,13,17,19,23,29,31]

theorem smallPrimes_scan : scan smallPrimes 4658179125599 1 = true := by
  decide +kernel


end ReciprocalSigma

open scoped BigOperators

namespace ReciprocalSigma

def firstTwelve : Finset ℕ := (smallPrimes ++ [37]).toFinset

theorem firstTwelve_props (p : ℕ) (hp : p ∈ firstTwelve) : p.Prime ∧ p ≤ 37 := by
  simp [firstTwelve, smallPrimes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem firstTwelve_prod : (∏ p ∈ firstTwelve, p) = 7420738134810 := by decide +kernel

theorem prime_any_above_thirty_one {q : ℕ} (h : 31 < q) (hq : q.Prime) : 37 ≤ q := by
  by_contra! hq37
  interval_cases q <;> exact (by decide : ¬ Nat.Prime _) hq

theorem prime_le_thirty_one_mem {q : ℕ} (hq : q.Prime) (h : q ≤ 31) : q ∈ smallPrimes := by
  have hc : ∀ q : Fin 32, Nat.Prime q.val → q.val ∈ smallPrimes := by decide +kernel
  exact hc ⟨q, by omega⟩ hq

theorem small_support {n : ℕ} (hn : 0 < n) (hbound : n < fourthCandidate)
    (hi : ∀ {p q : ℕ}, p.Prime → q.Prime → p < q → q ∣ n → p ∣ n) :
    ∀ q ∈ n.primeFactors, q ∈ smallPrimes := by
  intro q hq
  have hqPrime := Nat.prime_of_mem_primeFactors hq
  have hqn := Nat.dvd_of_mem_primeFactors hq
  by_cases hh : q ≤ 31
  · exact prime_le_thirty_one_mem hqPrime hh
  · have h37 := prime_any_above_thirty_one (by omega) hqPrime
    have hsub : firstTwelve ⊆ n.primeFactors := by
      intro p hp
      obtain ⟨hpPrime, hp37⟩ := firstTwelve_props p hp
      have hpd : p ∣ n := (lt_or_eq_of_le (hp37.trans h37)).elim
        (fun h => hi hpPrime hqPrime h hqn) (fun h => h.symm ▸ hqn)
      exact Nat.mem_primeFactors.mpr ⟨hpPrime, hpd, hn.ne'⟩
    have hd : (∏ p ∈ firstTwelve, p) ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
    rw [firstTwelve_prod] at hd
    have hl := Nat.le_of_dvd hn hd
    unfold fourthCandidate at hbound
    omega

theorem initial_exponents (ps : List ℕ) (hs : ps.Pairwise (· < ·)) (s : Finset ℕ)
    (e : ℕ → ℕ) (hsub : ∀ p ∈ s, p ∈ ps) (he : ∀ p ∈ s, 0 < e p)
    (hi : ∀ p ∈ ps, ∀ q ∈ s, p < q → p ∈ s) :
    ∃ es, fits ps es ∧
      powerMass ps es = ∏ p ∈ s, p ^ e p ∧
      factorTotal ps es = ∏ p ∈ s, localTotal p (e p) := by
  induction ps generalizing s with
  | nil =>
    have hEmpty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun p hp => List.not_mem_nil (hsub p hp))
    exact ⟨[], by simp [hEmpty, fits, powerMass, factorTotal]⟩
  | cons p ps ih =>
    obtain ⟨hgreater, hSorted⟩ := List.pairwise_cons.mp hs
    by_cases hps : p ∈ s
    · have hsub' (q : ℕ) (hq : q ∈ s.erase p) : q ∈ ps := by
        have hx := Finset.mem_erase.mp hq
        exact (List.mem_cons.mp (hsub q hx.2)).resolve_left hx.1
      have hi' (x : ℕ) (hx : x ∈ ps) (y : ℕ) (hy : y ∈ s.erase p) (hxy : x < y) :
          x ∈ s.erase p := Finset.mem_erase.mpr
        ⟨(hgreater x hx).ne', hi x (by simp [hx]) y (Finset.mem_erase.mp hy).2 hxy⟩
      obtain ⟨es, hf, hm, hg⟩ := ih hSorted (s.erase p) hsub'
        (fun q hq => he q (Finset.mem_erase.mp hq).2) hi'
      refine ⟨e p :: es, ⟨he p hps, hf⟩, ?_, ?_⟩
      · rw [powerMass, hm, Finset.mul_prod_erase s (fun q => q ^ e q) hps]
      · rw [factorTotal, hg, Finset.mul_prod_erase s (fun q => localTotal q (e q)) hps]
    · have hEmpty : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => by
        rcases List.mem_cons.mp (hsub q hq) with rfl | hq'
        · exact hps hq
        · exact hps (hi p (by simp) q hq (hgreater q hq')))
      exact ⟨[], by simp [hEmpty, fits, powerMass, factorTotal]⟩

theorem initial_below_four {n : ℕ} (hn : 0 < n) (hb : n < fourthCandidate)
    (hi : ∀ {p q : ℕ}, p.Prime → q.Prime → p < q → q ∣ n → p ∣ n) :
    sigmaSum n < 4 := by
  have hsub := small_support hn hb @hi
  have hzero : n ≠ 0 := hn.ne'
  have he (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hzero
      (Nat.dvd_of_mem_primeFactors hp)
  have hinit (p : ℕ) (hp : p ∈ smallPrimes) (q : ℕ) (hq : q ∈ n.primeFactors) (hpq : p < q) :
      p ∈ n.primeFactors := by
    have hpPrim : p.Prime := (firstTwelve_props p (by simp [firstTwelve, hp])).1
    exact Nat.mem_primeFactors.mpr
      ⟨hpPrim, hi hpPrim (Nat.prime_of_mem_primeFactors hq) hpq (Nat.dvd_of_mem_primeFactors hq), hzero⟩
  obtain ⟨es, hf, hm, hg⟩ := initial_exponents smallPrimes (by decide +kernel)
    n.primeFactors n.factorization hsub he hinit
  have hp (p : ℕ) (hp : p ∈ smallPrimes) : 2 ≤ p :=
    ((firstTwelve_props p (by simp [firstTwelve, hp])).1).two_le
  rw [← Nat.prod_primeFactors_pow_factorization hzero] at hm
  have hnBound : n ≤ 4658179125599 := by
    unfold fourthCandidate at hb
    omega
  have hc := scan_sound hp hf (hm.trans_le hnBound) (by norm_num : (0 : ℚ) ≤ 1) smallPrimes_scan
  rw [one_mul, hg, ← sigmaSum_factored hzero] at hc
  exact hc

theorem all_below_four (n : ℕ) (hn : 0 < n) (hb : n < fourthCandidate) : sigmaSum n < 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! h
    exact (not_lt_of_ge h) (initial_below_four hn hb
      (least_prime_support_initial hn h (fun m hm hmn => ih m hmn hm (hmn.trans hb))))

theorem fourth_is_least :
    IsLeast {k : ℕ | 0 < k ∧ Int.floor (sigmaSum k) = (4 : ℤ)} fourthCandidate := by
  refine ⟨fourthCandidate_mem, ?_⟩
  intro n h
  obtain ⟨hn, hfloor⟩ := h
  by_contra! hb
  have hlt := all_below_four n hn hb
  have hge := (Int.floor_eq_iff.mp hfloor).1
  norm_num at hge
  exact hlt.not_ge hge


end ReciprocalSigma
