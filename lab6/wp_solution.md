## 1.

```funny
sum_to_n(n: int)
    returns s: int
    uses i: int
{
    i = 0;
    s = 0;
    while (i < n)
    {
        s = s + i + 1;
        i = i + 1;
    }
}
```

### Спецификация

- Предусловие: $$P \equiv n \ge 0$$
- Постусловие: $$Q \equiv s = \frac{n(n+1)}{2}$$
- Инвариант цикла: $$I \equiv 0 \le i \le n \;\land\; s=\frac{i(i+1)}{2}$$

### Вычисление wp и доказательство

$$
\begin{aligned}
wp(body,I)
&= I[s \leftarrow s+i+1,\;i\leftarrow i+1]\\
&\equiv 0\le i+1\le n
 \land s+i+1=\frac{(i+1)(i+2)}2.
\end{aligned}
$$

Проверка инварианта:

$$
s+i+1=\frac{i(i+1)}2+i+1
=\frac{(i+1)(i+2)}2.
$$

Следовательно, при условии цикла \(i<n\) инвариант сохраняется.

## 2.

```funny
factorial(n: int)
    returns f: int
    uses i: int
{
    i = 1;
    f = 1;
    while (i <= n)
    {
        f = f * i;
        i = i + 1;
    }
}
```

### Спецификация

- Предусловие: $$P \equiv n\ge0$$
- Постусловие: $$Q \equiv f=n!$$
- Инвариант цикла: $$I \equiv 1\le i\le n+1 \;\land\; f=(i-1)!$$

### Вычисление wp и доказательство

$$
\begin{aligned}
wp(body,I)
&=I[f\leftarrow f\cdot i,\;i\leftarrow i+1]\\
&\equiv 1\le i+1\le n+1
 \land f\cdot i=((i+1)-1)!\\
&\equiv 1\le i+1\le n+1
 \land f\cdot i=i!.
\end{aligned}
$$

Проверка инварианта:

$$
f\cdot i=(i-1)!\cdot i=i!.
$$

Следовательно, при условии цикла $$i\le n$$ инвариант сохраняется.

## 3.

```funny
absolute(x: int)
    returns y: int
{
    if (x >= 0)
    {
        y = x;
    }
    else
    {
        y = 0 - x;
    }
}
```

### Спецификация

- Предусловие: $$P \equiv true$$
- Постусловие: $$Q \equiv y\ge0 \land y^2=x^2$$

### Вычисление wp и доказательство

$$
\begin{aligned}
wp(if\ B\ then\ C_1\ else\ C_2,Q)
={}&(B\Rightarrow wp(C_1,Q))\\
&\land(\neg B\Rightarrow wp(C_2,Q)).
\end{aligned}
$$

Для первой ветви:

$$
wp(y:=x,Q)\equiv x\ge0\land x^2=x^2.
$$

При условии ветви $$x\ge0$$ постусловие выполнено.

Для второй ветви:

$$
wp(y:=0-x,Q)\equiv -x\ge0\land(-x)^2=x^2.
$$

При условии ветви \(x<0\) постусловие также выполнено.

Обе ветви устанавливают \(Q\), поэтому

$$
wp(absolute,Q)\equiv true=P.
$$
