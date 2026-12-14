import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;

public final class FunnyRunner {
    public static void main(String[] args) throws Exception {
        if (args.length == 2 && args[0].equals("--batch")) {
            Class<?> module = Class.forName(args[1]);
            BufferedReader in = new BufferedReader(new InputStreamReader(System.in, "UTF-8"));
            for (String line; (line = in.readLine()) != null; ) {
                String[] parts = line.split("\t", -1);
                String[] callArgs = new String[parts.length - 1];
                System.arraycopy(parts, 1, callArgs, 0, callArgs.length);
                call(module, parts[0], callArgs);
            }
            return;
        }
        if (args.length < 2) {
            System.err.println("usage: FunnyRunner Module function [arg ...]");
            System.exit(3);
        }
        String[] callArgs = new String[args.length - 2];
        System.arraycopy(args, 2, callArgs, 0, callArgs.length);
        if (!call(Class.forName(args[0]), args[1], callArgs)) {
            System.exit(2);
        }
    }

    private static boolean call(Class<?> module, String name, String[] raw) throws Exception {
        try {
            Method method = find(module, name);
            Class<?>[] types = method.getParameterTypes();
            if (types.length != raw.length) {
                throw new IllegalArgumentException(
                        name + " expects " + types.length + " argument(s), got " + raw.length);
            }
            Object[] values = new Object[raw.length];
            for (int i = 0; i < raw.length; i++) {
                values[i] = types[i] == int.class ? (Object) Integer.parseInt(raw[i].trim()) : array(raw[i]);
            }
            Object result = method.invoke(null, values);
            StringBuilder out = new StringBuilder("OK");
            if (result instanceof int[]) {
                for (int v : (int[]) result) out.append('\t').append(v);
            } else if (result instanceof Object[]) {
                for (Object v : (Object[]) result) out.append('\t').append(show(v));
            } else {
                out.append('\t').append(show(result));
            }
            System.out.println(out);
            return true;
        } catch (InvocationTargetException e) {
            report(e.getCause());
        } catch (IllegalArgumentException | NoSuchMethodException e) {
            report(e);
        }
        return false;
    }

    private static void report(Throwable t) {
        System.out.println("EXC\t" + t.getClass().getName() + "\t" + t.getMessage());
    }

    private static Method find(Class<?> module, String name) throws NoSuchMethodException {
        for (Method m : module.getDeclaredMethods()) {
            if (m.getName().equals(name) && Modifier.isStatic(m.getModifiers())) return m;
        }
        throw new NoSuchMethodException("no function '" + name + "' in " + module.getName());
    }

    private static ImmutableIntArray array(String text) {
        String s = text.trim();
        if (!s.startsWith("[") || !s.endsWith("]")) {
            throw new IllegalArgumentException("array argument must look like [1,2,3], got " + text);
        }
        s = s.substring(1, s.length() - 1).trim();
        if (s.isEmpty()) return ImmutableIntArray.of();
        String[] items = s.split(",");
        int[] data = new int[items.length];
        for (int i = 0; i < items.length; i++) data[i] = Integer.parseInt(items[i].trim());
        return ImmutableIntArray.copyOf(data);
    }

    private static String show(Object v) {
        if (!(v instanceof ImmutableIntArray)) return String.valueOf(v);
        ImmutableIntArray a = (ImmutableIntArray) v;
        StringBuilder out = new StringBuilder("[");
        for (int i = 0; i < a.length(); i++) out.append(i > 0 ? ", " : "").append(a.get(i));
        return out.append(']').toString();
    }
}
