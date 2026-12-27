# The primitive discriminant in a quadratic decomposition

## 1. Statement

Let $K$ be an algebraically closed field of characteristic zero and $B$ the stabilized Koras–Russell algebra of [the factoriality theorem](Factorial.md). Suppose $B\simeq T[w]$ over $K$ and the marked function becomes

$$
g=A^2w^2+cw+b,\qquad A\ne0.
$$

Choose a greatest common divisor $D$ of $A$ and $c$. Write $A=DA_0$, $c=Dc_0$.

**Theorem.** For every $\alpha\in K$, the element

$$
H_\alpha=c_0^2-4A_0^2(b-\alpha)
$$

is prime in $T$. Two members with distinct parameters are relatively prime.

The [primitive form](../../KorasRussell/Discriminant/Primitive.lean) assumes $A_0,c_0$ relatively prime. The [pencil theorem](../../KorasRussell/Discriminant/Pencil.lean) constructs such factors, proves the universal divisibility property of $D$, and gives the result for every choice of greatest common divisor. The [specifications](../../Statements/Discriminant.lean) allow repeated factors in $A$, including common factors with $c$. The hypothesis $B\simeq T[w]$ does not require $T$ to be polynomial.

The theorem corresponds to the primality assertion of the tenth-cycle manuscript on the primitive discriminant, §1. The proof here uses a descent in the degree of polynomial solutions of a norm equation.

## 2. Relatively prime conjugates

Put $P=g-\alpha$ and $R=T[w,u]/(u^2-P)$. Since $R$ is the polynomial cover with $Q(u)=u^2+\alpha$, it is factorial and its units are constant. The same holds for $T[w]$. Each $P$ is prime by the corresponding assertion about $x-\alpha$.

In $R$, write conjugation as $U\mapsto\overline U$ and the norm as $N(U)=U\overline U$. Let

$$
V=M_0+uN_0,\qquad M_0=2AA_0w+c_0,\qquad N_0=2A_0 .
$$

Then $N(V)=H_\alpha$. Any common divisor of $V$ and $\overline V$ divides their sum $2M_0$. Its norm therefore divides both $M_0^2$ and $M_0^2-PN_0^2$. The linear polynomial $M_0$ is relatively prime to $P$ by degree and primality of $P$, and relatively prime to $N_0$ by primitivity. Hence this common divisor has unit norm and is a unit. See [Conjugates](../../KorasRussell/Discriminant/Conjugates.lean).

## 3. Descent in degree

Let $U=M+uN$ have constant norm and $N\ne0$. Let $N_+$ and $N_-$ be the coefficients of $u$ in $UV$ and $U\overline V$. Then

$$
N_++N_-=2NM_0,\qquad
N_+N_-=N^2 N(V)-N_0^2 N(U).
$$

The sum has degree $\deg N+1$ and the product has degree at most $2\deg N$. Thus one coefficient is zero or has degree less than $\deg N$. Iteration gives $r,s\ge0$ such that $UV^r\overline V^s$ is fixed by conjugation. This is the [degree descent](../../KorasRussell/Discriminant/PellDescent.lean).

Choose an irreducible divisor $U$ of $V$, which exists because $V$ is nonzero and has nonzero coefficient of $u$. Its norm divides $H_\alpha$, so is constant. The equality

$$
UV^r\overline V^s=\overline U\,\overline V^r V^s
$$

cannot have $r=s$, since then $U=\overline U$ would divide both conjugates. Cancelling common powers in the remaining cases gives $V\mid U$ or $V\mid\overline U$ by relative primality. Thus $V$ is prime in $R$.

Finally, if $V$ divides an element of $T$, so does $\overline V$. Their product $H_\alpha$ then divides the element in $R$, hence already in $T$ by comparing coefficients in the basis $1,u$ and evaluating at $w=0$. This [descent of primality](../../KorasRussell/Discriminant/PrimitiveNorm.lean) proves the assertion. Distinct members are relatively prime since their difference is a unit times $A_0^2$ and $A_0,c_0$ are relatively prime.
